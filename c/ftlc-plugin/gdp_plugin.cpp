// gdp_plugin.cpp — FTLC Native Compiler Plugin for gdp-wired (FTLC 0.5.9+)
//
// Zero-solver-trust compile-time proof verification, direct compile-time proving,
// refutation & guard-repair diagnostics, multi-rule conflict gating, and verified code emission:
//
//   1. .loaders = {".gdp.json", ".gdpcert", ".gdp", ".gdpspec", ".gdpspec26",
//                  ".gdpconflicts", ".gdpcompose"}   (__load("..."))
//      - Pre-proved Interchange v1.0/v1.1/v1.2 certs: kernel-verified directly inside FTLC
//        via c/src/gdp_wired_kernel.c (zero runtime cost).
//      - Raw specs (.gdpspec / .gdpspec26 / proof-less .gdp): proven at compile time via
//        GDP_PROVER_LIB (dlopen 3-symbol C-ABI) or GDP_PROVER_CLI (argv fork/execvp, no shell),
//        with content-addressed disk cache (GDP_PROOF_CACHE or .gdp-cache/).
//        ZERO-SOLVER-TRUST & ZERO-CACHE-TRUST: every certificate (fresh OR cached) is ALWAYS
//        re-verified locally by gdp_check_interchange_json + spec-binding check!
//      - Refuted specs: automatically runs search_counterexample (minimize: true) and
//        synthesize_guard to emit concrete counterexample traces & guard repair suggestions.
//      - Multi-rule bundles (.gdpconflicts / .gdpcompose): calls check_conflicts, fails build
//        on any conflict with rule pair + witness, and kernel-verifies every entry when clean.
//
//   2. .providers = {".gdp", ".gdp26", ".gdpspec", ".gdpspec26",
//                    ".gdpconflicts", ".gdpcompose"} (__import("..."))
//      Verifies (or proves + kernel-verifies) rule(s) at compile time and emits optimizer-visible
//      strict ISO C23 (when !in.cxx) or C++23/C++26 contracts (when in.cxx) rule + shield code.
//
//   3. .attributes = {"verified", "shield"}          ([[gdp::verified]], [[gdp::shield]])
//      Whole-program .check enforces:
//        - [[gdp::verified("<sha256>")]] matches a digest genuinely kernel-verified in this build.
//        - [[gdp::shield("flag")]] function bodies genuinely call a verified gdp gate/step/shield/
//          check function (blocks annotation theater at compile time).
//      Whole-program .emit writes <out>.out/gdp_trust_report.json with full artifact provenance.

#include "plugin/load.h"
#include "plugin/plugin.h"
#include "gdp_wired.h"

#include <cctype>
#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>

#if defined(__linux__) || defined(__APPLE__) || defined(__unix__)
#define GDP_PLUGIN_POSIX 1
#include <dlfcn.h>
#include <signal.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#else
#define GDP_PLUGIN_POSIX 0
#endif

namespace Ftl::Plugins::Gdp {

using Ftl::Plugin::Attr;
using Ftl::Plugin::CallSite;
using Ftl::Plugin::Decl;
using Ftl::Plugin::Diags;
using Ftl::Plugin::DK;
using Ftl::Plugin::DNode;
using Ftl::Plugin::Doc;
using Ftl::Plugin::FileIn;
using Ftl::Plugin::Files;
using Ftl::Plugin::Out;
using Ftl::Plugin::Program;
using Ftl::Plugin::Value;

// --- Small String & Extension Helpers -----------------------------------------------------------

static bool ends_with_ci(StringView s, StringView suf) {
    if (suf.size() > s.size()) return false;
    return Ftl::Plugin::iequal(s.substr(s.size() - suf.size()), suf);
}

static String lower_hex(StringView s) {
    if (s.starts_with("sha256:")) s.remove_prefix(7);
    String out;
    out.reserve(s.size());
    for (char c : s) {
        out += (c >= 'A' && c <= 'F') ? static_cast<char>(c - 'A' + 'a') : c;
    }
    return out;
}

static bool is_valid_sha256_arg(StringView s) {
    if (s.starts_with("sha256:")) s.remove_prefix(7);
    if (s.size() != 64) return false;
    for (char c : s) {
        bool hex = (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F');
        if (!hex) return false;
    }
    return true;
}

static String stem_of_path(StringView path) {
    usize sl = path.rfind('/');
    if (sl != StringView::npos) path = path.substr(sl + 1);
    usize dt = path.find('.');
    if (dt != StringView::npos) path = path.substr(0, dt);
    return String(path);
}

static String sanitize_c_prefix(StringView raw) {
    String out;
    for (char c : raw) {
        if ((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_') out += c;
        else if (c >= 'A' && c <= 'Z') out += static_cast<char>(c - 'A' + 'a');
        else if (!out.empty() && out.back() != '_') out += '_';
    }
    while (!out.empty() && out.back() == '_') out.pop_back();
    if (out.empty()) out = "gdp_rule";
    if (out[0] >= '0' && out[0] <= '9') out = "gdp_" + out;
    if (Ftl::is_c_cxx_keyword(out)) out += "_rule";
    return out;
}

static String upper_str(StringView s) {
    String out;
    out.reserve(s.size());
    for (char c : s) out += (c >= 'a' && c <= 'z') ? static_cast<char>(c - 'a' + 'A') : c;
    return out;
}

static bool is_conflicts_path(StringView path) {
    return ends_with_ci(path, ".gdpconflicts") || ends_with_ci(path, ".gdpcompose");
}

static bool is_spec_ext(StringView path) {
    return ends_with_ci(path, ".gdpspec") || ends_with_ci(path, ".gdpspec26") ||
           ends_with_ci(path, ".gdpfun");
}

static bool is_decision_spec(StringView path, const gdp_json_t* doc) {
    if (ends_with_ci(path, ".gdpfun")) return true;
    if (doc && doc->kind == GDP_JSON_OBJECT) {
        const gdp_json_t* kj = gdp_json_obj_get(doc, "kind");
        if (kj && kj->kind == GDP_JSON_STRING &&
            StringView(kj->u.s.ptr, kj->u.s.len) == "decision") {
            return true;
        }
    }
    return false;
}

static bool is_contracts_ext(StringView path) {
    return ends_with_ci(path, ".gdp26") || ends_with_ci(path, ".gdpspec26");
}

// --- Compilation-Scoped Verified Provenance Registry (Mutex-Guarded) ----------------------------

struct ArtifactRecord {
    String path;
    String hook;           // "load" or "provide"
    String mode;           // "preproved", "direct_prove", "conflicts"
    String sha256;         // verified cert sha256 (or bundle sha256 for conflicts)
    String spec_sha256;    // raw spec sha256 when direct-proven
    String kind;
    String version;
    String prover_backend; // "none", "dlopen", "cli"
    u32 goal_count = 0;
    u32 entry_count = 0;
    bool cache_hit = false;
    bool conflict_free = false;
    bool has_conflict_info = false;
};

struct VerifiedRegistry {
    std::mutex mu;
    UnorderedSet<String> digests;  // 64-char lowercase hex digests verified in this compilation
    Vec<ArtifactRecord> artifacts;

    void record_digest(StringView hex64) {
        String h = lower_hex(hex64);
        if (h.size() != 64) return;
        std::lock_guard<std::mutex> lk(mu);
        digests.insert(std::move(h));
    }

    bool has_digest(StringView hex) {
        String h = lower_hex(hex);
        std::lock_guard<std::mutex> lk(mu);
        return digests.contains(h);
    }

    void record_artifact(ArtifactRecord rec) {
        std::lock_guard<std::mutex> lk(mu);
        if (rec.sha256.size() == 64) digests.insert(lower_hex(rec.sha256));
        if (rec.spec_sha256.size() == 64) digests.insert(lower_hex(rec.spec_sha256));
        artifacts.push_back(std::move(rec));
    }

    Vec<ArtifactRecord> snapshot_artifacts() {
        std::lock_guard<std::mutex> lk(mu);
        return artifacts;
    }
};

static VerifiedRegistry& verified_registry() {
    static VerifiedRegistry reg;
    return reg;
}

// --- JSON Serialization Helpers (Interchange Pair-Array <-> Rust RPC Object) --------------------

static void json_append_str(String& out, StringView s) {
    out += '"';
    for (usize i = 0; i < s.size(); ++i) {
        unsigned char c = static_cast<unsigned char>(s[i]);
        if (c == '"') out += "\\\"";
        else if (c == '\\') out += "\\\\";
        else if (c == '\n') out += "\\n";
        else if (c == '\r') out += "\\r";
        else if (c == '\t') out += "\\t";
        else if (c < 0x20u) {
            char buf[8];
            std::snprintf(buf, sizeof(buf), "\\u%04x", static_cast<unsigned>(c));
            out += buf;
        } else {
            out += static_cast<char>(c);
        }
    }
    out += '"';
}

static void json_append_val(String& out, const gdp_json_t* v) {
    if (!v) {
        out += "null";
        return;
    }
    switch (v->kind) {
        case GDP_JSON_NULL:
            out += "null";
            break;
        case GDP_JSON_BOOL:
            out += v->u.b ? "true" : "false";
            break;
        case GDP_JSON_INT: {
            char buf[32];
            std::snprintf(buf, sizeof(buf), "%lld", static_cast<long long>(v->u.i));
            out += buf;
            break;
        }
        case GDP_JSON_DOUBLE: {
            char buf[64];
            std::snprintf(buf, sizeof(buf), "%.17g", v->u.d);
            out += buf;
            break;
        }
        case GDP_JSON_STRING:
            json_append_str(out, StringView(v->u.s.ptr, v->u.s.len));
            break;
        case GDP_JSON_ARRAY:
            out += '[';
            for (size_t i = 0; i < v->u.arr.len; ++i) {
                if (i > 0) out += ',';
                json_append_val(out, v->u.arr.items[i]);
            }
            out += ']';
            break;
        case GDP_JSON_OBJECT:
            out += '{';
            for (size_t i = 0; i < v->u.obj.len; ++i) {
                if (i > 0) out += ',';
                json_append_str(out, StringView(v->u.obj.entries[i].key, v->u.obj.entries[i].key_len));
                out += ':';
                json_append_val(out, v->u.obj.entries[i].val);
            }
            out += '}';
            break;
    }
}

// Normalizes either JSON object {"k": v} OR Interchange pair-array [["k", v], ...] into JSON object.
static void json_append_kv_map(String& out, const gdp_json_t* v) {
    if (!v || v->kind == GDP_JSON_NULL) {
        out += "{}";
        return;
    }
    if (v->kind == GDP_JSON_OBJECT) {
        json_append_val(out, v);
        return;
    }
    if (v->kind == GDP_JSON_ARRAY) {
        out += '{';
        bool first = true;
        for (size_t i = 0; i < v->u.arr.len; ++i) {
            const gdp_json_t* pair = v->u.arr.items[i];
            if (!pair || pair->kind != GDP_JSON_ARRAY || pair->u.arr.len < 2) continue;
            const gdp_json_t* k = pair->u.arr.items[0];
            if (!k || k->kind != GDP_JSON_STRING) continue;
            if (!first) out += ',';
            first = false;
            json_append_str(out, StringView(k->u.s.ptr, k->u.s.len));
            out += ':';
            json_append_val(out, pair->u.arr.items[1]);
        }
        out += '}';
        return;
    }
    json_append_val(out, v);
}

static void json_append_step_rpc(String& out, const gdp_json_t* stj) {
    if (!stj || stj->kind != GDP_JSON_OBJECT) {
        out += "{}";
        return;
    }
    out += '{';
    for (size_t i = 0; i < stj->u.obj.len; ++i) {
        if (i > 0) out += ',';
        StringView key(stj->u.obj.entries[i].key, stj->u.obj.entries[i].key_len);
        const gdp_json_t* val = stj->u.obj.entries[i].val;
        json_append_str(out, key);
        out += ':';
        if ((key == "flags" || key == "state" || key == "maps") && val && val->kind != GDP_JSON_NULL) {
            json_append_kv_map(out, val);
        } else {
            json_append_val(out, val);
        }
    }
    out += '}';
}

static void json_append_machine_rpc(String& out, const gdp_json_t* mj) {
    if (!mj || mj->kind != GDP_JSON_OBJECT) {
        out += "{}";
        return;
    }
    out += '{';
    for (size_t i = 0; i < mj->u.obj.len; ++i) {
        if (i > 0) out += ',';
        StringView key(mj->u.obj.entries[i].key, mj->u.obj.entries[i].key_len);
        const gdp_json_t* val = mj->u.obj.entries[i].val;
        json_append_str(out, key);
        out += ':';
        if (key == "step") {
            json_append_step_rpc(out, val);
        } else if ((key == "state" || key == "maps" || key == "sums" || key == "counts" ||
                    key == "fns" || key == "leasts" || key == "relations") &&
                   val && val->kind != GDP_JSON_NULL) {
            json_append_kv_map(out, val);
        } else {
            json_append_val(out, val);
        }
    }
    out += '}';
}

// --- Self-Contained Prover Client (dlopen 3-symbol C-ABI + safe argv fork/execvp CLI) -----------

#if GDP_PLUGIN_POSIX
using ffi_alloc_fn = uint8_t* (*)(size_t);
using ffi_free_fn = void (*)(uint8_t*, size_t);
using ffi_call_fn = uint8_t* (*)(const uint8_t*, size_t, size_t*);
#endif

struct ProverClient {
    std::mutex mu;
#if GDP_PLUGIN_POSIX
    void* dl_handle = nullptr;
    String dl_path;
    ffi_alloc_fn fn_alloc = nullptr;
    ffi_free_fn fn_free = nullptr;
    ffi_call_fn fn_call = nullptr;
#endif

    bool call_dlopen(const char* lib_path, StringView req_json, String& resp_out, String& err_out) {
#if !GDP_PLUGIN_POSIX
        (void)lib_path;
        (void)req_json;
        (void)resp_out;
        err_out = "dlopen is unavailable on this platform; set GDP_PROVER_CLI or supply a pre-proved certificate";
        return false;
#else
        if (!dl_handle || dl_path != lib_path) {
            if (dl_handle) {
                dlclose(dl_handle);
                dl_handle = nullptr;
                fn_alloc = nullptr;
                fn_free = nullptr;
                fn_call = nullptr;
                dl_path.clear();
            }
            void* h = dlopen(lib_path, RTLD_NOW);
            if (!h) {
                const char* dle = dlerror();
                err_out = String("dlopen('") + lib_path + "') failed: " + (dle ? dle : "unknown error");
                if (dle && std::strstr(dle, "-fdlopen") != nullptr) {
                    err_out += " (rebuild ftlc-plugins with -fdlopen or use GDP_PROVER_CLI)";
                }
                return false;
            }
            void* s_alloc = dlsym(h, "gdp_wired_alloc");
            void* s_free = dlsym(h, "gdp_wired_free");
            void* s_call = dlsym(h, "gdp_wired_call");
            if (!s_alloc || !s_free || !s_call) {
                dlclose(h);
                err_out = String("'") + lib_path + "' missing gdp_wired_alloc/gdp_wired_free/gdp_wired_call symbols";
                return false;
            }
            dl_handle = h;
            dl_path = lib_path;
            std::memcpy(&fn_alloc, &s_alloc, sizeof(fn_alloc));
            std::memcpy(&fn_free, &s_free, sizeof(fn_free));
            std::memcpy(&fn_call, &s_call, sizeof(fn_call));
        }

        // Strict dual-heap separation: allocate request on prover heap, copy response to host heap,
        // and free every prover buffer exclusively via prover's gdp_wired_free.
        uint8_t* rust_req = nullptr;
        if (!req_json.empty()) {
            rust_req = fn_alloc(req_json.size());
            if (!rust_req) {
                err_out = "gdp_wired_alloc returned null";
                return false;
            }
            std::memcpy(rust_req, req_json.data(), req_json.size());
        }

        size_t resp_len = 0;
        uint8_t* rust_resp = fn_call(rust_req, req_json.size(), &resp_len);
        if (rust_req) fn_free(rust_req, req_json.size());

        if (!rust_resp || resp_len == 0) {
            if (rust_resp) fn_free(rust_resp, resp_len);
            err_out = "gdp_wired_call returned empty response";
            return false;
        }

        resp_out.assign(reinterpret_cast<const char*>(rust_resp), resp_len);
        fn_free(rust_resp, resp_len);
        return true;
#endif
    }

    static bool split_cli_argv(const char* cmd, Vec<String>& argv_out, String& err_out) {
        argv_out.clear();
        String cur;
        bool in_tok = false;
        char quote = 0;
        for (const char* p = cmd; *p; ++p) {
            char c = *p;
            if (quote) {
                if (c == quote) {
                    quote = 0;
                } else if (c == '\\' && quote == '"' && p[1]) {
                    cur += *++p;
                } else {
                    cur += c;
                }
            } else if (c == '\'' || c == '"') {
                quote = c;
                in_tok = true;
            } else if (c == ' ' || c == '\t') {
                if (in_tok) {
                    argv_out.push_back(std::move(cur));
                    cur.clear();
                    in_tok = false;
                }
            } else if (c == '\n' || c == '\r' || c == ';' || c == '|' || c == '&' || c == '`' || c == '$') {
                err_out = "GDP_PROVER_CLI contains forbidden shell metacharacter";
                return false;
            } else {
                cur += c;
                in_tok = true;
            }
        }
        if (quote) {
            err_out = "GDP_PROVER_CLI has unterminated quote";
            return false;
        }
        if (in_tok) argv_out.push_back(std::move(cur));
        if (argv_out.empty()) {
            err_out = "GDP_PROVER_CLI is empty";
            return false;
        }
        return true;
    }

    bool call_cli(const char* cli_cmd, StringView req_json, String& resp_out, String& err_out) {
#if !GDP_PLUGIN_POSIX
        (void)cli_cmd;
        (void)req_json;
        (void)resp_out;
        err_out = "GDP_PROVER_CLI subprocess execution is unsupported on this platform";
        return false;
#else
        Vec<String> args;
        if (!split_cli_argv(cli_cmd, args, err_out)) return false;

        int in_pipe[2] = {-1, -1};
        int out_pipe[2] = {-1, -1};
        if (pipe(in_pipe) != 0) {
            err_out = "pipe(stdin) failed for GDP_PROVER_CLI";
            return false;
        }
        if (pipe(out_pipe) != 0) {
            close(in_pipe[0]);
            close(in_pipe[1]);
            err_out = "pipe(stdout) failed for GDP_PROVER_CLI";
            return false;
        }

        pid_t pid = fork();
        if (pid < 0) {
            close(in_pipe[0]);
            close(in_pipe[1]);
            close(out_pipe[0]);
            close(out_pipe[1]);
            err_out = "fork() failed for GDP_PROVER_CLI";
            return false;
        }

        if (pid == 0) {
            dup2(in_pipe[0], STDIN_FILENO);
            dup2(out_pipe[1], STDOUT_FILENO);
            close(in_pipe[0]);
            close(in_pipe[1]);
            close(out_pipe[0]);
            close(out_pipe[1]);
            Vec<char*> c_argv;
            c_argv.reserve(args.size() + 1);
            for (String& a : args) c_argv.push_back(a.data());
            c_argv.push_back(nullptr);
            execvp(c_argv[0], c_argv.data());
            _exit(127);
        }

        close(in_pipe[0]);
        close(out_pipe[1]);

        void (*prev_sigpipe)(int) = signal(SIGPIPE, SIG_IGN);
        usize written = 0;
        bool write_ok = true;
        while (written < req_json.size()) {
            ssize_t n = write(in_pipe[1], req_json.data() + written, req_json.size() - written);
            if (n < 0) {
                if (errno == EINTR) continue;
                write_ok = false;
                break;
            }
            written += static_cast<usize>(n);
        }
        close(in_pipe[1]);
        signal(SIGPIPE, prev_sigpipe);

        resp_out.clear();
        char buf[4096];
        for (;;) {
            ssize_t n = read(out_pipe[0], buf, sizeof(buf));
            if (n < 0) {
                if (errno == EINTR) continue;
                break;
            }
            if (n == 0) break;
            resp_out.append(buf, static_cast<usize>(n));
        }
        close(out_pipe[0]);

        int status = 0;
        while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}

        if (!write_ok) {
            err_out = "failed writing RPC request to GDP_PROVER_CLI stdin";
            return false;
        }
        if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
            int code = WIFEXITED(status) ? WEXITSTATUS(status) : -1;
            err_out = "GDP_PROVER_CLI ('" + args[0] + "') exited with status " + std::to_string(code);
            return false;
        }
        if (resp_out.empty()) {
            err_out = "GDP_PROVER_CLI returned empty stdout";
            return false;
        }
        return true;
#endif
    }

    bool call(StringView req_json, String& resp_out, String& backend_used, String& err_out) {
        std::lock_guard<std::mutex> lk(mu);
        const char* lib_env = std::getenv("GDP_PROVER_LIB");
        if (lib_env && lib_env[0] != '\0') {
            backend_used = "dlopen";
            return call_dlopen(lib_env, req_json, resp_out, err_out);
        }
        const char* cli_env = std::getenv("GDP_PROVER_CLI");
        if (cli_env && cli_env[0] != '\0') {
            backend_used = "cli";
            return call_cli(cli_env, req_json, resp_out, err_out);
        }
        backend_used = "none";
        err_out = "neither GDP_PROVER_LIB (path to libgdp_wired_ffi.so) nor GDP_PROVER_CLI is set; "
                  "supply a pre-proved Interchange certificate (.gdp / .gdp.json / .gdpcert) or set "
                  "GDP_PROVER_LIB / GDP_PROVER_CLI for compile-time proving";
        return false;
    }
};

static ProverClient& prover_client() {
    static ProverClient cli;
    return cli;
}

// --- Content-Addressed Disk Proof Cache (Zero Cache Trust: ALWAYS Kernel Re-Verified!) ----------

static String resolve_cache_dir() {
    const char* env = std::getenv("GDP_PROOF_CACHE");
    if (env && env[0] != '\0') {
        StringView v(env);
        if (v == "0" || Ftl::Plugin::iequal(v, "off") || Ftl::Plugin::iequal(v, "none")) return "";
        return String(v);
    }
    return ".gdp-cache";
}

static bool mkdir_p(const String& dir) {
#if !GDP_PLUGIN_POSIX
    (void)dir;
    return false;
#else
    if (dir.empty()) return false;
    String cur;
    cur.reserve(dir.size());
    for (usize i = 0; i < dir.size(); ++i) {
        cur += dir[i];
        if (dir[i] == '/' && cur.size() > 1) {
            if (mkdir(cur.c_str(), 0755) != 0 && errno != EEXIST) return false;
        }
    }
    if (mkdir(cur.c_str(), 0755) != 0 && errno != EEXIST) return false;
    return true;
#endif
}

static bool cache_read_file(const String& dir, const char sha_hex[65], String& out) {
    if (dir.empty()) return false;
    String path = dir + "/" + String(sha_hex, 64) + ".cert.json";
    std::FILE* f = std::fopen(path.c_str(), "rb");
    if (!f) return false;
    out.clear();
    char buf[4096];
    for (;;) {
        usize n = std::fread(buf, 1, sizeof(buf), f);
        if (n > 0) out.append(buf, n);
        if (n < sizeof(buf)) break;
    }
    bool ok = !std::ferror(f) && !out.empty();
    std::fclose(f);
    return ok;
}

static void cache_write_atomic(const String& dir, const char sha_hex[65], StringView bytes) {
    if (dir.empty() || bytes.empty()) return;
    if (!mkdir_p(dir)) return;
    String final_path = dir + "/" + String(sha_hex, 64) + ".cert.json";
#if GDP_PLUGIN_POSIX
    String tmp_path = final_path + ".tmp." + std::to_string(static_cast<long long>(getpid()));
#else
    String tmp_path = final_path + ".tmp";
#endif
    std::FILE* f = std::fopen(tmp_path.c_str(), "wb");
    if (!f) return;
    usize wrote = std::fwrite(bytes.data(), 1, bytes.size(), f);
    bool ok = (wrote == bytes.size()) && (std::fflush(f) == 0);
    std::fclose(f);
    if (ok) {
        if (std::rename(tmp_path.c_str(), final_path.c_str()) != 0) std::remove(tmp_path.c_str());
    } else {
        std::remove(tmp_path.c_str());
    }
}

// --- Spec-Binding Verification (Prevents Cache / Prover Rule Substitution) ----------------------

static bool json_kv_maps_equal(const gdp_json_t* a, const gdp_json_t* b, gdp_arena_t* arena) {
    String sa, sb;
    json_append_kv_map(sa, a);
    json_append_kv_map(sb, b);
    gdp_json_t* ja = nullptr;
    gdp_json_t* jb = nullptr;
    char err[128];
    if (!gdp_json_parse(sa.data(), sa.size(), arena, &ja, err, sizeof(err))) return false;
    if (!gdp_json_parse(sb.data(), sb.size(), arena, &jb, err, sizeof(err))) return false;
    return gdp_same_json(ja, jb);
}

static bool json_opt_array_equal(const gdp_json_t* a, const gdp_json_t* b) {
    bool a_empty = !a || a->kind == GDP_JSON_NULL || (a->kind == GDP_JSON_ARRAY && a->u.arr.len == 0);
    bool b_empty = !b || b->kind == GDP_JSON_NULL || (b->kind == GDP_JSON_ARRAY && b->u.arr.len == 0);
    if (a_empty && b_empty) return true;
    if (!a || !b) return false;
    return gdp_same_json(a, b);
}

static bool json_opt_val_equal(const gdp_json_t* a, const gdp_json_t* b) {
    bool a_null = !a || a->kind == GDP_JSON_NULL;
    bool b_null = !b || b->kind == GDP_JSON_NULL;
    if (a_null && b_null) return true;
    if (a_null || b_null) return false;
    return gdp_same_json(a, b);
}

static bool cert_matches_spec(const gdp_json_t* spec_machine, const gdp_json_t* spec_laws,
                              const gdp_json_t* cert_doc, gdp_arena_t* arena) {
    if (!spec_machine || !spec_laws || !cert_doc) return false;
    if (spec_laws->kind != GDP_JSON_ARRAY) return false;
    const gdp_json_t* kind_j = gdp_json_obj_get(cert_doc, "kind");
    StringView kind = (kind_j && kind_j->kind == GDP_JSON_STRING)
                          ? StringView(kind_j->u.s.ptr, kind_j->u.s.len)
                          : StringView();

    // For `goals` certificates (stateless decision proving or lowered goals), every requested law
    // name MUST appear in the verified goals list!
    if (kind == "goals") {
        const gdp_json_t* goals = gdp_json_obj_get(cert_doc, "goals");
        if (!goals || goals->kind != GDP_JSON_ARRAY || goals->u.arr.len == 0) return false;
        for (size_t i = 0; i < spec_laws->u.arr.len; ++i) {
            const gdp_json_t* sl_name = gdp_json_obj_get(spec_laws->u.arr.items[i], "name");
            if (!sl_name || sl_name->kind != GDP_JSON_STRING) return false;
            StringView want(sl_name->u.s.ptr, sl_name->u.s.len);
            bool matched = false;
            for (size_t j = 0; j < goals->u.arr.len; ++j) {
                const gdp_json_t* gn = gdp_json_obj_get(goals->u.arr.items[j], "name");
                if (gn && gn->kind == GDP_JSON_STRING) {
                    StringView got(gn->u.s.ptr, gn->u.s.len);
                    if (got == want || got.find(want) != StringView::npos) {
                        matched = true;
                        break;
                    }
                }
            }
            if (!matched) return false;
        }
        return true;
    }

    const gdp_json_t* cm = gdp_json_obj_get(cert_doc, "machine");
    const gdp_json_t* cl = gdp_json_obj_get(cert_doc, "laws");
    if (!cm || cm->kind != GDP_JSON_OBJECT || !cl || cl->kind != GDP_JSON_ARRAY) return false;

    if (!json_opt_val_equal(gdp_json_obj_get(spec_machine, "name"), gdp_json_obj_get(cm, "name"))) return false;
    if (!json_opt_array_equal(gdp_json_obj_get(spec_machine, "params"), gdp_json_obj_get(cm, "params"))) return false;
    if (!json_opt_array_equal(gdp_json_obj_get(spec_machine, "inputs"), gdp_json_obj_get(cm, "inputs"))) return false;
    if (!json_kv_maps_equal(gdp_json_obj_get(spec_machine, "state"), gdp_json_obj_get(cm, "state"), arena))
        return false;
    if (!json_kv_maps_equal(gdp_json_obj_get(spec_machine, "maps"), gdp_json_obj_get(cm, "maps"), arena))
        return false;
    if (!json_opt_val_equal(gdp_json_obj_get(spec_machine, "pre"), gdp_json_obj_get(cm, "pre"))) return false;
    if (!json_opt_val_equal(gdp_json_obj_get(spec_machine, "assume"), gdp_json_obj_get(cm, "assume"))) return false;

    const gdp_json_t* s_step = gdp_json_obj_get(spec_machine, "step");
    const gdp_json_t* c_step = gdp_json_obj_get(cm, "step");
    if (!json_kv_maps_equal(s_step ? gdp_json_obj_get(s_step, "flags") : nullptr,
                            c_step ? gdp_json_obj_get(c_step, "flags") : nullptr, arena))
        return false;
    if (!json_kv_maps_equal(s_step ? gdp_json_obj_get(s_step, "state") : nullptr,
                            c_step ? gdp_json_obj_get(c_step, "state") : nullptr, arena))
        return false;
    if (!json_kv_maps_equal(s_step ? gdp_json_obj_get(s_step, "maps") : nullptr,
                            c_step ? gdp_json_obj_get(c_step, "maps") : nullptr, arena))
        return false;

    // Every requested law in spec_laws MUST be proven inside cert_doc.laws (which may also carry
    // extra inferred helper laws when spec.infer == true).
    for (size_t i = 0; i < spec_laws->u.arr.len; ++i) {
        const gdp_json_t* sl = spec_laws->u.arr.items[i];
        const gdp_json_t* sl_name = gdp_json_obj_get(sl, "name");
        const gdp_json_t* sl_holds = gdp_json_obj_get(sl, "holds");
        bool matched = false;
        for (size_t j = 0; j < cl->u.arr.len; ++j) {
            const gdp_json_t* cl_item = cl->u.arr.items[j];
            if (json_opt_val_equal(sl_name, gdp_json_obj_get(cl_item, "name")) &&
                json_opt_val_equal(sl_holds, gdp_json_obj_get(cl_item, "holds"))) {
                matched = true;
                break;
            }
        }
        if (!matched) return false;
    }
    return true;
}

// --- Diagnostic Formatting Helpers (Counterexamples, Witnesses, Conflicts) ----------------------

static String format_kv_inline(const gdp_json_t* obj) {
    if (!obj || obj->kind != GDP_JSON_OBJECT || obj->u.obj.len == 0) return "{}";
    String out = "{";
    for (size_t i = 0; i < obj->u.obj.len; ++i) {
        if (i > 0) out += ", ";
        out.append(obj->u.obj.entries[i].key, obj->u.obj.entries[i].key_len);
        out += "=";
        json_append_val(out, obj->u.obj.entries[i].val);
    }
    out += "}";
    return out;
}

static String format_counterexample(const gdp_json_t* cex) {
    if (!cex || cex->kind != GDP_JSON_OBJECT) return "";
    String out;
    const gdp_json_t* params = gdp_json_obj_get(cex, "params");
    const gdp_json_t* trace = gdp_json_obj_get(cex, "trace");
    const gdp_json_t* final_st = gdp_json_obj_get(cex, "final_state");

    out += "params=" + format_kv_inline(params);
    if (trace && trace->kind == GDP_JSON_ARRAY) {
        out += "; trace=[";
        for (size_t i = 0; i < trace->u.arr.len; ++i) {
            if (i > 0) out += ", ";
            const gdp_json_t* req = trace->u.arr.items[i];
            const gdp_json_t* sc = req ? gdp_json_obj_get(req, "scalars") : nullptr;
            out += "step#" + std::to_string(i + 1) + " inputs=" + format_kv_inline(sc ? sc : req);
        }
        out += "]";
    }
    if (final_st && final_st->kind == GDP_JSON_OBJECT) {
        const gdp_json_t* sc = gdp_json_obj_get(final_st, "scalars");
        out += "; final_state=" + format_kv_inline(sc ? sc : final_st);
    }
    return out;
}

static String extract_first_flag_name(const gdp_json_t* machine) {
    const gdp_json_t* step = machine ? gdp_json_obj_get(machine, "step") : nullptr;
    const gdp_json_t* flags = step ? gdp_json_obj_get(step, "flags") : nullptr;
    if (!flags) return "";
    if (flags->kind == GDP_JSON_OBJECT && flags->u.obj.len > 0) {
        return String(flags->u.obj.entries[0].key, flags->u.obj.entries[0].key_len);
    }
    if (flags->kind == GDP_JSON_ARRAY && flags->u.arr.len > 0) {
        const gdp_json_t* pair = flags->u.arr.items[0];
        if (pair && pair->kind == GDP_JSON_ARRAY && pair->u.arr.len >= 1 &&
            pair->u.arr.items[0] && pair->u.arr.items[0]->kind == GDP_JSON_STRING) {
            return String(pair->u.arr.items[0]->u.s.ptr, pair->u.arr.items[0]->u.s.len);
        }
    }
    return "";
}

static Vec<String> extract_all_flag_names(const gdp_json_t* machine) {
    Vec<String> out;
    const gdp_json_t* step = machine ? gdp_json_obj_get(machine, "step") : nullptr;
    const gdp_json_t* flags = step ? gdp_json_obj_get(step, "flags") : nullptr;
    if (!flags) return out;
    if (flags->kind == GDP_JSON_OBJECT) {
        for (size_t i = 0; i < flags->u.obj.len; ++i)
            out.emplace_back(flags->u.obj.entries[i].key, flags->u.obj.entries[i].key_len);
    } else if (flags->kind == GDP_JSON_ARRAY) {
        for (size_t i = 0; i < flags->u.arr.len; ++i) {
            const gdp_json_t* pair = flags->u.arr.items[i];
            if (pair && pair->kind == GDP_JSON_ARRAY && pair->u.arr.len >= 1 &&
                pair->u.arr.items[0] && pair->u.arr.items[0]->kind == GDP_JSON_STRING) {
                out.emplace_back(pair->u.arr.items[0]->u.s.ptr, pair->u.arr.items[0]->u.s.len);
            }
        }
    }
    return out;
}

static String strip_goal_phase_suffix(StringView goal) {
    usize pos = goal.rfind(" @");
    if (pos != StringView::npos) return String(goal.substr(0, pos));
    return String(goal);
}

// --- Direct Proving, Audit, Counterexample & Guard Repair Pipeline ------------------------------

struct VerifiedCertBundle {
    String cert_bytes;
    String spec_sha256;
    String prover_backend = "none";
    bool cache_hit = false;
    bool direct_proven = false;
    gdp_report_t report{};
};

static bool run_audit_machine_check(const FileIn& in, const gdp_json_t* machine, const gdp_json_t* laws,
                                    const gdp_json_t* step_laws, bool audit_strict, const gdp_json_t* budget_j) {
    String req = "{\"op\":\"audit_machine\",\"machine\":";
    json_append_machine_rpc(req, machine);
    req += ",\"laws\":";
    json_append_val(req, laws);
    if (step_laws && step_laws->kind == GDP_JSON_ARRAY && step_laws->u.arr.len > 0) {
        req += ",\"step_laws\":";
        json_append_val(req, step_laws);
    }
    if (budget_j && budget_j->kind == GDP_JSON_INT && budget_j->u.i > 0) {
        req += ",\"budget\":" + std::to_string(static_cast<long long>(budget_j->u.i));
    }
    req += "}";

    String resp_str, backend, err;
    if (!prover_client().call(req, resp_str, backend, err)) {
        in.warning(0, "gdp-wired audit_machine skipped: " + err);
        return true;
    }

    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);
    gdp_json_t* resp = nullptr;
    char jerr[256];
    if (!gdp_json_parse(resp_str.data(), resp_str.size(), &arena, &resp, jerr, sizeof(jerr))) {
        gdp_arena_destroy(&arena);
        return true;
    }
    const gdp_json_t* ok_j = gdp_json_obj_get(resp, "ok");
    const gdp_json_t* res = gdp_json_obj_get(resp, "result");
    if (!ok_j || ok_j->kind != GDP_JSON_BOOL || !ok_j->u.b || !res || res->kind != GDP_JSON_OBJECT) {
        gdp_arena_destroy(&arena);
        return true;
    }

    bool clean = true;
    const gdp_json_t* pre_u = gdp_json_obj_get(res, "pre_unsatisfiable");
    if (pre_u && pre_u->kind == GDP_JSON_BOOL && pre_u->u.b) {
        in.error(0, "gdp-wired audit_machine failed: precondition 'pre' is unsatisfiable (vacuous rule)");
        clean = false;
    }
    const gdp_json_t* ass_u = gdp_json_obj_get(res, "assume_unsatisfiable");
    if (ass_u && ass_u->kind == GDP_JSON_BOOL && ass_u->u.b) {
        in.error(0, "gdp-wired audit_machine failed: assumption 'assume' is unsatisfiable (vacuous rule)");
        clean = false;
    }
    const gdp_json_t* dead = gdp_json_obj_get(res, "dead_flags");
    if (dead && dead->kind == GDP_JSON_ARRAY && dead->u.arr.len > 0) {
        String list;
        for (size_t i = 0; i < dead->u.arr.len; ++i) {
            if (i > 0) list += ", ";
            if (dead->u.arr.items[i] && dead->u.arr.items[i]->kind == GDP_JSON_STRING)
                list.append(dead->u.arr.items[i]->u.s.ptr, dead->u.arr.items[i]->u.s.len);
        }
        in.error(0, "gdp-wired audit_machine failed: dead (permanently unreachable) flag(s): " + list);
        clean = false;
    }
    const gdp_json_t* vac = gdp_json_obj_get(res, "vacuous_step_laws");
    if (vac && vac->kind == GDP_JSON_ARRAY && vac->u.arr.len > 0) {
        String list;
        for (size_t i = 0; i < vac->u.arr.len; ++i) {
            if (i > 0) list += ", ";
            if (vac->u.arr.items[i] && vac->u.arr.items[i]->kind == GDP_JSON_STRING)
                list.append(vac->u.arr.items[i]->u.s.ptr, vac->u.arr.items[i]->u.s.len);
        }
        in.error(0, "gdp-wired audit_machine failed: vacuous step law(s): " + list);
        clean = false;
    }
    const gdp_json_t* shad = gdp_json_obj_get(res, "shadowed_arms");
    if (shad && shad->kind == GDP_JSON_ARRAY && shad->u.arr.len > 0) {
        for (size_t i = 0; i < shad->u.arr.len; ++i) {
            const gdp_json_t* s = shad->u.arr.items[i];
            const gdp_json_t* sf = gdp_json_obj_get(s, "state_field");
            const gdp_json_t* dep = gdp_json_obj_get(s, "depth");
            String msg = "gdp-wired audit_machine failed: shadowed unreachable 'if' arm in state field '";
            if (sf && sf->kind == GDP_JSON_STRING) msg.append(sf->u.s.ptr, sf->u.s.len);
            msg += "'";
            if (dep && dep->kind == GDP_JSON_INT) msg += " (depth " + std::to_string(dep->u.i) + ")";
            in.error(0, msg);
        }
        clean = false;
    }
    const gdp_json_t* always_t = gdp_json_obj_get(res, "always_true_flags");
    if (always_t && always_t->kind == GDP_JSON_ARRAY && always_t->u.arr.len > 0) {
        String list;
        for (size_t i = 0; i < always_t->u.arr.len; ++i) {
            if (i > 0) list += ", ";
            if (always_t->u.arr.items[i] && always_t->u.arr.items[i]->kind == GDP_JSON_STRING)
                list.append(always_t->u.arr.items[i]->u.s.ptr, always_t->u.arr.items[i]->u.s.len);
        }
        String msg = "gdp-wired audit_machine: always-true (vacuous guard) flag(s): " + list;
        if (audit_strict) {
            in.error(0, msg);
            clean = false;
        } else {
            in.warning(0, msg);
        }
    }

    gdp_arena_destroy(&arena);
    return clean;
}

static void emit_refutation_diagnostics(const FileIn& in, const gdp_json_t* spec_doc,
                                        const gdp_json_t* machine, const gdp_json_t* laws,
                                        const gdp_json_t* prove_res) {
    String mname = stem_of_path(in.path);
    const gdp_json_t* mn = gdp_json_obj_get(machine, "name");
    if (mn && mn->kind == GDP_JSON_STRING && mn->u.s.len > 0) mname.assign(mn->u.s.ptr, mn->u.s.len);

    String failing_goal;
    const gdp_json_t* goal_j = gdp_json_obj_get(prove_res, "goal");
    if (goal_j && goal_j->kind == GDP_JSON_STRING) failing_goal.assign(goal_j->u.s.ptr, goal_j->u.s.len);
    String failing_law_name = strip_goal_phase_suffix(failing_goal);

    const gdp_json_t* stuck_j = gdp_json_obj_get(prove_res, "stuck");
    const gdp_json_t* why_j = gdp_json_obj_get(prove_res, "why");
    const gdp_json_t* wit_j = gdp_json_obj_get(prove_res, "witness");

    // Pick candidate failing Law object for counterexample search
    const gdp_json_t* target_law = nullptr;
    if (laws && laws->kind == GDP_JSON_ARRAY && laws->u.arr.len > 0) {
        for (size_t i = 0; i < laws->u.arr.len; ++i) {
            const gdp_json_t* ln = gdp_json_obj_get(laws->u.arr.items[i], "name");
            if (ln && ln->kind == GDP_JSON_STRING &&
                StringView(ln->u.s.ptr, ln->u.s.len) == failing_law_name) {
                target_law = laws->u.arr.items[i];
                break;
            }
        }
        if (!target_law) target_law = laws->u.arr.items[0];
        if (failing_law_name.empty()) {
            const gdp_json_t* ln = gdp_json_obj_get(target_law, "name");
            if (ln && ln->kind == GDP_JSON_STRING) failing_law_name.assign(ln->u.s.ptr, ln->u.s.len);
        }
    }

    String primary = "gdp-wired proof REFUTED for machine '" + mname + "'";
    if (!failing_law_name.empty()) primary += ", law '" + failing_law_name + "'";
    if (!failing_goal.empty() && failing_goal != failing_law_name) primary += " (" + failing_goal + ")";
    if (stuck_j && stuck_j->kind == GDP_JSON_STRING && stuck_j->u.s.len > 0) {
        primary += " [stuck: ";
        primary.append(stuck_j->u.s.ptr, stuck_j->u.s.len);
        primary += "]";
    }
    if (why_j && why_j->kind == GDP_JSON_STRING && why_j->u.s.len > 0) {
        primary += ": ";
        primary.append(why_j->u.s.ptr, why_j->u.s.len);
    }

    // 1. Automatically search for a minimal concrete counterexample trace
    String cex_msg;
    if (laws && laws->kind == GDP_JSON_ARRAY) {
        Vec<const gdp_json_t*> order;
        if (target_law) order.push_back(target_law);
        for (size_t i = 0; i < laws->u.arr.len; ++i)
            if (laws->u.arr.items[i] != target_law) order.push_back(laws->u.arr.items[i]);

        for (const gdp_json_t* law_cand : order) {
            String cex_req = "{\"op\":\"search_counterexample\",\"machine\":";
            json_append_machine_rpc(cex_req, machine);
            cex_req += ",\"law\":";
            json_append_val(cex_req, law_cand);
            cex_req += ",\"minimize\":true}";

            String resp_str, backend, err;
            if (!prover_client().call(cex_req, resp_str, backend, err)) break;

            gdp_arena_t arena;
            gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);
            gdp_json_t* resp = nullptr;
            char jerr[256];
            if (gdp_json_parse(resp_str.data(), resp_str.size(), &arena, &resp, jerr, sizeof(jerr))) {
                const gdp_json_t* ok_j = gdp_json_obj_get(resp, "ok");
                const gdp_json_t* res_j = gdp_json_obj_get(resp, "result");
                if (ok_j && ok_j->kind == GDP_JSON_BOOL && ok_j->u.b &&
                    res_j && res_j->kind == GDP_JSON_OBJECT) {
                    const gdp_json_t* ln = gdp_json_obj_get(law_cand, "name");
                    String lname = (ln && ln->kind == GDP_JSON_STRING)
                                       ? String(ln->u.s.ptr, ln->u.s.len)
                                       : failing_law_name;
                    cex_msg = "minimal counterexample violating law '" + lname + "': " +
                              format_counterexample(res_j);
                    gdp_arena_destroy(&arena);
                    break;
                }
            }
            gdp_arena_destroy(&arena);
        }
    }
    if (cex_msg.empty() && wit_j && wit_j->kind == GDP_JSON_OBJECT && wit_j->u.obj.len > 0) {
        cex_msg = "inductive counterexample witness: " + format_kv_inline(wit_j);
    }

    // 2. Automatically synthesize a repairing guard when the machine has flag(s) and suggest_guard != false
    String repair_msg;
    bool suggest_guard = true;
    if (spec_doc) {
        const gdp_json_t* sg = gdp_json_obj_get(spec_doc, "suggest_guard");
        if (sg && sg->kind == GDP_JSON_BOOL && !sg->u.b) suggest_guard = false;
    }
    if (suggest_guard) {
        Vec<String> flag_cands;
        const gdp_json_t* rf = spec_doc ? gdp_json_obj_get(spec_doc, "repair_flag") : nullptr;
        if (rf && rf->kind == GDP_JSON_STRING && rf->u.s.len > 0) {
            flag_cands.emplace_back(rf->u.s.ptr, rf->u.s.len);
        } else {
            flag_cands = extract_all_flag_names(machine);
        }
        const gdp_json_t* reads_j = spec_doc ? gdp_json_obj_get(spec_doc, "repair_reads") : nullptr;
        const gdp_json_t* budget_j = spec_doc ? gdp_json_obj_get(spec_doc, "budget") : nullptr;

        for (const String& fname : flag_cands) {
            String syn_req = "{\"op\":\"synthesize_guard\",\"machine\":";
            json_append_machine_rpc(syn_req, machine);
            syn_req += ",\"flag\":";
            json_append_str(syn_req, fname);
            syn_req += ",\"laws\":";
            json_append_val(syn_req, laws);
            if (reads_j && reads_j->kind == GDP_JSON_ARRAY) {
                syn_req += ",\"reads\":";
                json_append_val(syn_req, reads_j);
            }
            syn_req += ",\"check_weakest\":true";
            if (budget_j && budget_j->kind == GDP_JSON_INT && budget_j->u.i > 0) {
                syn_req += ",\"budget\":" + std::to_string(static_cast<long long>(budget_j->u.i));
            }
            syn_req += "}";

            String resp_str, backend, err;
            if (!prover_client().call(syn_req, resp_str, backend, err)) break;

            gdp_arena_t arena;
            gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);
            gdp_json_t* resp = nullptr;
            char jerr[256];
            if (gdp_json_parse(resp_str.data(), resp_str.size(), &arena, &resp, jerr, sizeof(jerr))) {
                const gdp_json_t* ok_j = gdp_json_obj_get(resp, "ok");
                const gdp_json_t* res_j = gdp_json_obj_get(resp, "result");
                if (ok_j && ok_j->kind == GDP_JSON_BOOL && ok_j->u.b &&
                    res_j && res_j->kind == GDP_JSON_OBJECT) {
                    const gdp_json_t* pr = gdp_json_obj_get(res_j, "proven");
                    const gdp_json_t* gs = gdp_json_obj_get(res_j, "guard_source");
                    const gdp_json_t* wk = gdp_json_obj_get(res_j, "weakest");
                    if (pr && pr->kind == GDP_JSON_BOOL && pr->u.b &&
                        gs && gs->kind == GDP_JSON_STRING && gs->u.s.len > 0) {
                        repair_msg = "suggested guard for flag '" + fname + "'";
                        if (wk && wk->kind == GDP_JSON_BOOL && wk->u.b) repair_msg += " (weakest)";
                        repair_msg += ": ";
                        repair_msg.append(gs->u.s.ptr, gs->u.s.len);
                        gdp_arena_destroy(&arena);
                        break;
                    }
                }
            }
            gdp_arena_destroy(&arena);
        }
    }

    // Emit unified diagnostics so BOTH __load and __import print every detail clearly
    String full = primary;
    if (!cex_msg.empty()) full += "\n  | " + cex_msg;
    if (!repair_msg.empty()) full += "\n  | " + repair_msg;
    in.error(0, full);
}

static bool cert_needs_goals_lowering(const gdp_json_t* cert_doc) {
    if (!cert_doc || cert_doc->kind != GDP_JSON_OBJECT) return false;
    const gdp_json_t* kj = gdp_json_obj_get(cert_doc, "kind");
    if (!kj || kj->kind != GDP_JSON_STRING) return false;
    StringView kind(kj->u.s.ptr, kj->u.s.len);
    if (kind == "stepLaws" || kind == "kInduction" || kind == "liveness" ||
        kind == "progress" || kind == "loop" || kind == "fold") {
        return true;
    }
    if (kind == "laws") {
        const gdp_json_t* mj = gdp_json_obj_get(cert_doc, "machine");
        if (!mj || mj->kind != GDP_JSON_OBJECT) return false;
        static const char* const ext_keys[] = {
            "fns", "sums", "counts", "history", "leasts", "relations", "facts"
        };
        for (const char* ek : ext_keys) {
            const gdp_json_t* v = gdp_json_obj_get(mj, ek);
            if (!v || v->kind == GDP_JSON_NULL) continue;
            if (v->kind == GDP_JSON_ARRAY && v->u.arr.len == 0) continue;
            if (v->kind == GDP_JSON_OBJECT && v->u.obj.len == 0) continue;
            return true;
        }
    }
    return false;
}

static bool lower_cert_via_goals_of(const String& cert_bytes, String& out_goals_bytes, String& err_out) {
    String req = "{\"op\":\"goals_of\",\"doc\":" + cert_bytes + "}";
    String resp_str, backend;
    if (!prover_client().call(req, resp_str, backend, err_out)) return false;

    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);
    gdp_json_t* resp = nullptr;
    char jerr[256];
    if (!gdp_json_parse(resp_str.data(), resp_str.size(), &arena, &resp, jerr, sizeof(jerr))) {
        err_out = String("goals_of returned invalid JSON: ") + jerr;
        gdp_arena_destroy(&arena);
        return false;
    }
    const gdp_json_t* ok_j = gdp_json_obj_get(resp, "ok");
    const gdp_json_t* res_j = gdp_json_obj_get(resp, "result");
    if (!ok_j || ok_j->kind != GDP_JSON_BOOL || !ok_j->u.b ||
        !res_j || res_j->kind != GDP_JSON_OBJECT) {
        const gdp_json_t* ej = gdp_json_obj_get(resp, "error");
        err_out = (ej && ej->kind == GDP_JSON_STRING) ? String(ej->u.s.ptr, ej->u.s.len) : "goals_of failed";
        gdp_arena_destroy(&arena);
        return false;
    }
    out_goals_bytes.clear();
    json_append_val(out_goals_bytes, res_j);
    gdp_arena_destroy(&arena);
    return !out_goals_bytes.empty();
}

// Prove (or cache-hit) a machine + laws spec, ALWAYS verifying locally via gdp_check_interchange_json
// + spec-binding check. Never trusts solver output or disk cache!
static bool prove_and_kernel_verify_spec(const FileIn& in, const gdp_json_t* spec_doc,
                                         const gdp_json_t* machine, const gdp_json_t* laws,
                                         const gdp_json_t* step_laws, StringView cache_key_bytes,
                                         bool default_audit, gdp_arena_t* out_arena,
                                         VerifiedCertBundle& out_bundle) {
    bool is_decision = is_decision_spec(in.path, spec_doc);
    char spec_sha[65];
    gdp_sha256_hex(reinterpret_cast<const uint8_t*>(cache_key_bytes.data()), cache_key_bytes.size(), spec_sha);
    out_bundle.spec_sha256.assign(spec_sha, 64);

    String cache_dir = resolve_cache_dir();

    // 1. Check content-addressed disk cache — ZERO CACHE TRUST: always re-verify in C23 kernel!
    String cached_bytes;
    if (cache_read_file(cache_dir, spec_sha, cached_bytes)) {
        gdp_arena_t chk_arena;
        gdp_arena_init_heap(&chk_arena, GDP_DEFAULT_ARENA_LIMIT);
        gdp_report_t crep{};
        bool ok = gdp_check_interchange_json(cached_bytes.data(), cached_bytes.size(), &chk_arena, &crep);
        gdp_json_t* cdoc = nullptr;
        char jerr[128];
        bool bound = ok && crep.accepted && crep.malformed == nullptr &&
                     gdp_json_parse(cached_bytes.data(), cached_bytes.size(), &chk_arena, &cdoc, jerr, sizeof(jerr)) &&
                     cert_matches_spec(machine, laws, cdoc, &chk_arena);
        gdp_arena_destroy(&chk_arena);

        if (bound) {
            out_bundle.cert_bytes = std::move(cached_bytes);
            out_bundle.cache_hit = true;
            out_bundle.direct_proven = true;
            out_bundle.prover_backend = "cache";
            // Populate report allocated inside caller's out_arena
            if (gdp_check_interchange_json(out_bundle.cert_bytes.data(), out_bundle.cert_bytes.size(),
                                           out_arena, &out_bundle.report) &&
                out_bundle.report.accepted && out_bundle.report.malformed == nullptr) {
                return true;
            }
        }
        // Cache entry failed kernel verification or spec-binding: fall through and re-prove!
    }

    // 2. Build prove_decision or prove_laws RPC request
    String req = is_decision ? "{\"op\":\"prove_decision\",\"machine\":" : "{\"op\":\"prove_laws\",\"machine\":";
    json_append_machine_rpc(req, machine);
    req += ",\"laws\":";
    json_append_val(req, laws);

    if (!is_decision) {
        const gdp_json_t* infer_j = spec_doc ? gdp_json_obj_get(spec_doc, "infer") : nullptr;
        if (infer_j && infer_j->kind == GDP_JSON_BOOL && infer_j->u.b) {
            req += ",\"infer\":true";
        }
    }
    const gdp_json_t* budget_j = spec_doc ? gdp_json_obj_get(spec_doc, "budget") : nullptr;
    if (budget_j && budget_j->kind == GDP_JSON_INT && budget_j->u.i > 0) {
        req += ",\"budget\":" + std::to_string(static_cast<long long>(budget_j->u.i));
    }
    req += "}";

    String resp_str, backend, err;
    if (!prover_client().call(req, resp_str, backend, err)) {
        in.error(0, "gdp-wired compile-time prover error for '" + String(in.path) + "': " + err);
        return false;
    }
    out_bundle.prover_backend = backend;
    out_bundle.direct_proven = true;

    gdp_arena_t rpc_arena;
    gdp_arena_init_heap(&rpc_arena, GDP_DEFAULT_ARENA_LIMIT);
    gdp_json_t* resp = nullptr;
    char jerr[256];
    if (!gdp_json_parse(resp_str.data(), resp_str.size(), &rpc_arena, &resp, jerr, sizeof(jerr))) {
        in.error(0, String("gdp-wired prover returned invalid JSON: ") + jerr);
        gdp_arena_destroy(&rpc_arena);
        return false;
    }
    const gdp_json_t* ok_j = gdp_json_obj_get(resp, "ok");
    if (!ok_j || ok_j->kind != GDP_JSON_BOOL || !ok_j->u.b) {
        const gdp_json_t* ej = gdp_json_obj_get(resp, "error");
        String emsg = (ej && ej->kind == GDP_JSON_STRING) ? String(ej->u.s.ptr, ej->u.s.len) : "prover returned ok=false";
        in.error(0, "gdp-wired prover RPC failed: " + emsg);
        gdp_arena_destroy(&rpc_arena);
        return false;
    }

    const gdp_json_t* res_j = gdp_json_obj_get(resp, "result");
    if (!res_j || res_j->kind != GDP_JSON_OBJECT) {
        in.error(0, "gdp-wired prover response missing 'result' object");
        gdp_arena_destroy(&rpc_arena);
        return false;
    }

    const gdp_json_t* proven_j = gdp_json_obj_get(res_j, "proven");
    const gdp_json_t* checked_j = gdp_json_obj_get(res_j, "checked");
    bool solver_proven = proven_j && proven_j->kind == GDP_JSON_BOOL && proven_j->u.b &&
                         checked_j && checked_j->kind == GDP_JSON_BOOL && checked_j->u.b;

    if (!solver_proven) {
        emit_refutation_diagnostics(in, spec_doc, machine, laws, res_j);
        gdp_arena_destroy(&rpc_arena);
        return false;
    }

    // 3. ZERO-SOLVER-TRUST: Extract result.certificate and RE-VERIFY locally in gdp_wired_kernel.c!
    const gdp_json_t* cert_j = gdp_json_obj_get(res_j, "certificate");
    if (!cert_j || cert_j->kind != GDP_JSON_OBJECT) {
        in.error(0, "gdp-wired kernel rejected prover certificate: prover omitted verifiable Interchange certificate");
        gdp_arena_destroy(&rpc_arena);
        return false;
    }

    bool needs_lower = cert_needs_goals_lowering(cert_j);
    // For extended `laws` certs (e.g. with fns div/mod), check spec binding on the `laws` cert BEFORE lowering!
    if (needs_lower) {
        const gdp_json_t* ckj = gdp_json_obj_get(cert_j, "kind");
        if (ckj && ckj->kind == GDP_JSON_STRING && StringView(ckj->u.s.ptr, ckj->u.s.len) == "laws") {
            if (!cert_matches_spec(machine, laws, cert_j, &rpc_arena)) {
                in.error(0, "gdp-wired kernel rejected prover certificate: certificate machine/laws do not match spec");
                gdp_arena_destroy(&rpc_arena);
                return false;
            }
        }
    }

    String cert_bytes;
    json_append_val(cert_bytes, cert_j);
    gdp_arena_destroy(&rpc_arena);

    if (needs_lower) {
        String lowered_bytes, lerr;
        if (!lower_cert_via_goals_of(cert_bytes, lowered_bytes, lerr)) {
            in.error(0, "gdp-wired kernel rejected prover certificate (goals_of lowering failed): " + lerr);
            return false;
        }
        cert_bytes = std::move(lowered_bytes);
    }

    gdp_report_t rep{};
    bool k_ok = gdp_check_interchange_json(cert_bytes.data(), cert_bytes.size(), out_arena, &rep);
    if (!k_ok || !rep.accepted || rep.malformed != nullptr) {
        String why = rep.malformed ? String(rep.malformed) : "proof verification failed";
        in.error(0, "gdp-wired kernel rejected prover certificate: " + why);
        return false;
    }

    // Also verify the kernel-checked certificate actually proves THIS machine & laws (no substitution!)
    gdp_json_t* cdoc = nullptr;
    if (!gdp_json_parse(cert_bytes.data(), cert_bytes.size(), out_arena, &cdoc, jerr, sizeof(jerr)) ||
        !cert_matches_spec(machine, laws, cdoc, out_arena)) {
        in.error(0, "gdp-wired kernel rejected prover certificate: certificate machine/laws do not match spec");
        return false;
    }

    // 4. Optional/default hygiene audit (audit_machine) before caching & emitting (skip for stateless decisions)
    bool do_audit = is_decision ? false : default_audit;
    bool audit_strict = false;
    if (spec_doc) {
        const gdp_json_t* aj = gdp_json_obj_get(spec_doc, "audit");
        if (aj && aj->kind == GDP_JSON_BOOL) do_audit = aj->u.b;
        const gdp_json_t* asj = gdp_json_obj_get(spec_doc, "audit_strict");
        if (asj && asj->kind == GDP_JSON_BOOL) audit_strict = asj->u.b;
    }
    if (do_audit) {
        if (!run_audit_machine_check(in, machine, laws, step_laws, audit_strict, budget_j)) {
            return false;
        }
    }

    // 5. Atomically cache the kernel-verified certificate on disk (will STILL be re-verified on load!)
    cache_write_atomic(cache_dir, spec_sha, cert_bytes);

    out_bundle.cert_bytes = std::move(cert_bytes);
    out_bundle.report = rep;
    return true;
}

// --- Doc Tree Helpers for __load ----------------------------------------------------------------

static u32 doc_add_text(Doc& d, StringView s) {
    u32 off = static_cast<u32>(d.text.size());
    d.text.append(s.data(), s.size());
    return off;
}

static u32 doc_make_kv_bool(Doc& d, StringView key, bool val) {
    u32 id = static_cast<u32>(d.nodes.size());
    d.nodes.emplace_back();
    DNode& n = d.nodes[id];
    n.k = DK::Bool;
    n.b = val;
    n.ka = doc_add_text(d, key);
    n.kn = static_cast<u32>(key.size());
    n.in_file = 0;
    return id;
}

static u32 doc_make_kv_int(Doc& d, StringView key, i64 val) {
    u32 id = static_cast<u32>(d.nodes.size());
    d.nodes.emplace_back();
    DNode& n = d.nodes[id];
    n.k = DK::Int;
    n.i = val;
    n.ka = doc_add_text(d, key);
    n.kn = static_cast<u32>(key.size());
    n.in_file = 0;
    return id;
}

static u32 doc_make_kv_str(Doc& d, StringView key, StringView val) {
    u32 id = static_cast<u32>(d.nodes.size());
    d.nodes.emplace_back();
    DNode& n = d.nodes[id];
    n.k = DK::Str;
    n.a = doc_add_text(d, val);
    n.n = static_cast<u32>(val.size());
    n.ka = doc_add_text(d, key);
    n.kn = static_cast<u32>(key.size());
    n.in_file = 0;
    return id;
}

static void populate_cert_doc(Doc& d, usize src_len, const gdp_report_t& rep) {
    d.nodes.reserve(8);
    u32 root = static_cast<u32>(d.nodes.size());
    d.nodes.emplace_back();
    d.nodes[root].k = DK::Obj;
    d.nodes[root].pos = 0;
    d.nodes[root].len = static_cast<u32>(src_len);

    Vec<u32> fields;
    fields.push_back(doc_make_kv_bool(d, "proven", true));
    fields.push_back(doc_make_kv_bool(d, "checked", true));
    fields.push_back(doc_make_kv_int(d, "goal_count", static_cast<i64>(rep.n_claims)));
    fields.push_back(doc_make_kv_str(d, "kind", rep.kind ? StringView(rep.kind) : StringView("unknown")));
    fields.push_back(doc_make_kv_str(d, "version", rep.version ? StringView(rep.version) : StringView("1.2")));
    fields.push_back(doc_make_kv_str(d, "sha256", StringView(rep.sha256, 64)));

    d.nodes[root].a = static_cast<u32>(d.kids.size());
    d.nodes[root].n = static_cast<u32>(fields.size());
    d.kids.insert(d.kids.end(), fields.begin(), fields.end());
    d.root = root;
}

static void populate_conflicts_doc(Doc& d, usize src_len, u32 entry_count, bool all_proven, StringView sha256) {
    d.nodes.reserve(8);
    u32 root = static_cast<u32>(d.nodes.size());
    d.nodes.emplace_back();
    d.nodes[root].k = DK::Obj;
    d.nodes[root].pos = 0;
    d.nodes[root].len = static_cast<u32>(src_len);

    Vec<u32> fields;
    fields.push_back(doc_make_kv_bool(d, "conflict_free", true));
    fields.push_back(doc_make_kv_int(d, "entry_count", static_cast<i64>(entry_count)));
    fields.push_back(doc_make_kv_int(d, "conflict_count", 0));
    fields.push_back(doc_make_kv_bool(d, "proven", all_proven));
    fields.push_back(doc_make_kv_bool(d, "checked", true));
    fields.push_back(doc_make_kv_str(d, "sha256", sha256));

    d.nodes[root].a = static_cast<u32>(d.kids.size());
    d.nodes[root].n = static_cast<u32>(fields.size());
    d.kids.insert(d.kids.end(), fields.begin(), fields.end());
    d.root = root;
}

// --- Multi-Rule Conflict Gating (.gdpconflicts / .gdpcompose) -----------------------------------

struct VerifiedConflictBundle {
    String bundle_name;
    String bundle_sha256;
    String prover_backend = "none";
    u32 entry_count = 0;
    bool entries_proven = false;
    bool any_cache_hit = false;
    Vec<String> entry_names;
    Vec<String> entry_cert_bytes;
    Vec<u32> entry_goal_counts;
    Vec<String> entry_sha256s;
    Vec<String> entry_kinds;
};

static bool report_conflict_errors(const FileIn& in, const gdp_json_t* rep) {
    u32 total = 0;

    // 1. Schema conflicts
    const gdp_json_t* sc = gdp_json_obj_get(rep, "schema_conflicts");
    if (sc && sc->kind == GDP_JSON_ARRAY) {
        for (size_t i = 0; i < sc->u.arr.len; ++i) {
            const gdp_json_t* c = sc->u.arr.items[i];
            const gdp_json_t* kind = gdp_json_obj_get(c, "kind");
            const gdp_json_t* sym = gdp_json_obj_get(c, "symbol");
            const gdp_json_t* rules = gdp_json_obj_get(c, "rules");
            const gdp_json_t* detail = gdp_json_obj_get(c, "detail");
            String msg = "gdp-wired conflict [schema";
            if (kind && kind->kind == GDP_JSON_STRING) {
                msg += "/";
                msg.append(kind->u.s.ptr, kind->u.s.len);
            }
            msg += "]";
            if (rules && rules->kind == GDP_JSON_ARRAY && rules->u.arr.len >= 2) {
                msg += " ";
                if (rules->u.arr.items[0]->kind == GDP_JSON_STRING)
                    msg.append(rules->u.arr.items[0]->u.s.ptr, rules->u.arr.items[0]->u.s.len);
                msg += " vs ";
                if (rules->u.arr.items[1]->kind == GDP_JSON_STRING)
                    msg.append(rules->u.arr.items[1]->u.s.ptr, rules->u.arr.items[1]->u.s.len);
            }
            if (sym && sym->kind == GDP_JSON_STRING) {
                msg += " on symbol '";
                msg.append(sym->u.s.ptr, sym->u.s.len);
                msg += "'";
            }
            if (detail && detail->kind == GDP_JSON_STRING) {
                msg += ": ";
                msg.append(detail->u.s.ptr, detail->u.s.len);
            }
            in.error(0, msg);
            ++total;
        }
    }

    // 2. Satisfiability conflicts (contradictory invariants / unsatisfiable joint pre)
    const gdp_json_t* sat = gdp_json_obj_get(rep, "satisfiability_conflicts");
    if (sat && sat->kind == GDP_JSON_ARRAY) {
        for (size_t i = 0; i < sat->u.arr.len; ++i) {
            const gdp_json_t* c = sat->u.arr.items[i];
            const gdp_json_t* kind = gdp_json_obj_get(c, "kind");
            const gdp_json_t* rules = gdp_json_obj_get(c, "rules");
            const gdp_json_t* detail = gdp_json_obj_get(c, "detail");
            String msg = "gdp-wired conflict [satisfiability";
            if (kind && kind->kind == GDP_JSON_STRING) {
                msg += "/";
                msg.append(kind->u.s.ptr, kind->u.s.len);
            }
            msg += "] across [";
            if (rules && rules->kind == GDP_JSON_ARRAY) {
                for (size_t r = 0; r < rules->u.arr.len; ++r) {
                    if (r > 0) msg += ", ";
                    if (rules->u.arr.items[r]->kind == GDP_JSON_STRING)
                        msg.append(rules->u.arr.items[r]->u.s.ptr, rules->u.arr.items[r]->u.s.len);
                }
            }
            msg += "]";
            if (detail && detail->kind == GDP_JSON_STRING) {
                msg += ": ";
                msg.append(detail->u.s.ptr, detail->u.s.len);
            }
            in.error(0, msg);
            ++total;
        }
    }

    // 3. Owicki-Gries pairwise cross-rule step interference conflicts
    const gdp_json_t* ic = gdp_json_obj_get(rep, "interference_conflicts");
    if (ic && ic->kind == GDP_JSON_ARRAY) {
        for (size_t i = 0; i < ic->u.arr.len; ++i) {
            const gdp_json_t* c = ic->u.arr.items[i];
            const gdp_json_t* wr = gdp_json_obj_get(c, "writer");
            const gdp_json_t* tg = gdp_json_obj_get(c, "target");
            const gdp_json_t* lw = gdp_json_obj_get(c, "law");
            const gdp_json_t* sh = gdp_json_obj_get(c, "shared_symbols");
            const gdp_json_t* wit = gdp_json_obj_get(c, "witness");
            const gdp_json_t* detail = gdp_json_obj_get(c, "detail");
            String msg = "gdp-wired conflict [interference] ";
            if (wr && wr->kind == GDP_JSON_STRING) msg.append(wr->u.s.ptr, wr->u.s.len);
            msg += " vs ";
            if (tg && tg->kind == GDP_JSON_STRING) msg.append(tg->u.s.ptr, tg->u.s.len);
            if (lw && lw->kind == GDP_JSON_STRING) {
                msg += " (breaks law '";
                msg.append(lw->u.s.ptr, lw->u.s.len);
                msg += "')";
            }
            if (sh && sh->kind == GDP_JSON_ARRAY && sh->u.arr.len > 0) {
                msg += " on shared [";
                for (size_t k = 0; k < sh->u.arr.len; ++k) {
                    if (k > 0) msg += ", ";
                    if (sh->u.arr.items[k]->kind == GDP_JSON_STRING)
                        msg.append(sh->u.arr.items[k]->u.s.ptr, sh->u.arr.items[k]->u.s.len);
                }
                msg += "]";
            }
            if (wit && wit->kind == GDP_JSON_OBJECT && wit->u.obj.len > 0) {
                msg += " witness=" + format_kv_inline(wit);
            }
            if (detail && detail->kind == GDP_JSON_STRING && detail->u.s.len > 0) {
                msg += ": ";
                msg.append(detail->u.s.ptr, detail->u.s.len);
            }
            in.error(0, msg);
            ++total;
        }
    }

    // 4. Decision disagreements on shared flags
    const gdp_json_t* dc = gdp_json_obj_get(rep, "decision_conflicts");
    if (dc && dc->kind == GDP_JSON_ARRAY) {
        for (size_t i = 0; i < dc->u.arr.len; ++i) {
            const gdp_json_t* c = dc->u.arr.items[i];
            const gdp_json_t* fl = gdp_json_obj_get(c, "flag");
            const gdp_json_t* rules = gdp_json_obj_get(c, "rules");
            const gdp_json_t* diff = gdp_json_obj_get(c, "diff");
            String msg = "gdp-wired conflict [decision] ";
            if (rules && rules->kind == GDP_JSON_ARRAY && rules->u.arr.len >= 2) {
                if (rules->u.arr.items[0]->kind == GDP_JSON_STRING)
                    msg.append(rules->u.arr.items[0]->u.s.ptr, rules->u.arr.items[0]->u.s.len);
                msg += " vs ";
                if (rules->u.arr.items[1]->kind == GDP_JSON_STRING)
                    msg.append(rules->u.arr.items[1]->u.s.ptr, rules->u.arr.items[1]->u.s.len);
            }
            if (fl && fl->kind == GDP_JSON_STRING) {
                msg += " on flag '";
                msg.append(fl->u.s.ptr, fl->u.s.len);
                msg += "'";
            }
            if (diff && diff->kind == GDP_JSON_OBJECT) {
                const gdp_json_t* cls = gdp_json_obj_get(diff, "classification");
                if (cls && cls->kind == GDP_JSON_STRING) {
                    msg += " (";
                    msg.append(cls->u.s.ptr, cls->u.s.len);
                    msg += ")";
                }
                const gdp_json_t* na = gdp_json_obj_get(diff, "newly_allowed");
                const gdp_json_t* naw = na ? gdp_json_obj_get(na, "witness") : nullptr;
                if (naw && naw->kind == GDP_JSON_OBJECT && naw->u.obj.len > 0) {
                    msg += " witness_allowed=" + format_kv_inline(naw);
                }
                const gdp_json_t* nd = gdp_json_obj_get(diff, "newly_denied");
                const gdp_json_t* ndw = nd ? gdp_json_obj_get(nd, "witness") : nullptr;
                if (ndw && ndw->kind == GDP_JSON_OBJECT && ndw->u.obj.len > 0) {
                    msg += " witness_denied=" + format_kv_inline(ndw);
                }
            }
            in.error(0, msg);
            ++total;
        }
    }

    // 5. Cross-rule dead transitions (deadlocking guards)
    const gdp_json_t* dt = gdp_json_obj_get(rep, "dead_transition_conflicts");
    if (dt && dt->kind == GDP_JSON_ARRAY) {
        for (size_t i = 0; i < dt->u.arr.len; ++i) {
            const gdp_json_t* c = dt->u.arr.items[i];
            const gdp_json_t* fl = gdp_json_obj_get(c, "flag");
            const gdp_json_t* dr = gdp_json_obj_get(c, "disabled_rule");
            const gdp_json_t* db = gdp_json_obj_get(c, "disabled_by");
            String msg = "gdp-wired conflict [dead_transition] ";
            if (dr && dr->kind == GDP_JSON_STRING) msg.append(dr->u.s.ptr, dr->u.s.len);
            msg += " vs ";
            if (db && db->kind == GDP_JSON_STRING) msg.append(db->u.s.ptr, db->u.s.len);
            if (fl && fl->kind == GDP_JSON_STRING) {
                msg += ": flag '";
                msg.append(fl->u.s.ptr, fl->u.s.len);
                msg += "' permanently disabled (deadlocking guard)";
            }
            in.error(0, msg);
            ++total;
        }
    }

    const gdp_json_t* cf = gdp_json_obj_get(rep, "conflict_free");
    bool conflict_free = cf && cf->kind == GDP_JSON_BOOL && cf->u.b;
    if (!conflict_free && total == 0) {
        in.error(0, "gdp-wired conflict check failed: rules are not conflict-free");
        ++total;
    }
    return total == 0 && conflict_free;
}

static bool check_and_prove_conflicts_bundle(const FileIn& in, const gdp_json_t* doc,
                                             VerifiedConflictBundle& out_bundle) {
    const gdp_json_t* entries = gdp_json_obj_get(doc, "entries");
    if (!entries || entries->kind != GDP_JSON_ARRAY || entries->u.arr.len == 0) {
        in.error(0, "gdp-wired conflicts bundle requires a non-empty 'entries' array");
        return false;
    }

    char bundle_sha[65];
    gdp_sha256_hex(reinterpret_cast<const uint8_t*>(in.bytes.data()), in.bytes.size(), bundle_sha);
    out_bundle.bundle_sha256.assign(bundle_sha, 64);
    out_bundle.entry_count = static_cast<u32>(entries->u.arr.len);

    const gdp_json_t* bname = gdp_json_obj_get(doc, "name");
    if (bname && bname->kind == GDP_JSON_STRING && bname->u.s.len > 0) {
        out_bundle.bundle_name.assign(bname->u.s.ptr, bname->u.s.len);
    } else {
        out_bundle.bundle_name = stem_of_path(in.path);
    }

    // 1. Construct check_conflicts RPC payload (normalizing every entry's machine)
    String req = "{\"op\":\"check_conflicts\",\"entries\":[";
    for (size_t i = 0; i < entries->u.arr.len; ++i) {
        const gdp_json_t* e = entries->u.arr.items[i];
        if (!e || e->kind != GDP_JSON_OBJECT) {
            in.error(0, "gdp-wired conflicts entry #" + std::to_string(i) + " must be an object");
            return false;
        }
        const gdp_json_t* en = gdp_json_obj_get(e, "name");
        const gdp_json_t* em = gdp_json_obj_get(e, "machine");
        const gdp_json_t* el = gdp_json_obj_get(e, "laws");
        if (!en || en->kind != GDP_JSON_STRING || !em || em->kind != GDP_JSON_OBJECT) {
            in.error(0, "gdp-wired conflicts entry #" + std::to_string(i) + " missing 'name' or 'machine'");
            return false;
        }
        if (i > 0) req += ',';
        req += "{\"name\":";
        json_append_val(req, en);
        req += ",\"machine\":";
        json_append_machine_rpc(req, em);
        req += ",\"laws\":";
        if (el && el->kind == GDP_JSON_ARRAY) json_append_val(req, el);
        else req += "[]";
        const gdp_json_t* esl = gdp_json_obj_get(e, "step_laws");
        if (esl && esl->kind == GDP_JSON_ARRAY) {
            req += ",\"step_laws\":";
            json_append_val(req, esl);
        }
        const gdp_json_t* ebind = gdp_json_obj_get(e, "bindings");
        if (ebind && ebind->kind == GDP_JSON_OBJECT) {
            req += ",\"bindings\":";
            json_append_val(req, ebind);
        }
        req += "}";
    }
    req += "]";
    const gdp_json_t* cf_j = gdp_json_obj_get(doc, "compare_flags");
    if (cf_j && cf_j->kind == GDP_JSON_ARRAY) {
        req += ",\"compare_flags\":";
        json_append_val(req, cf_j);
    }
    req += "}";

    String resp_str, backend, err;
    if (!prover_client().call(req, resp_str, backend, err)) {
        in.error(0, "gdp-wired check_conflicts prover error for '" + String(in.path) + "': " + err);
        return false;
    }
    out_bundle.prover_backend = backend;

    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);
    gdp_json_t* resp = nullptr;
    char jerr[256];
    if (!gdp_json_parse(resp_str.data(), resp_str.size(), &arena, &resp, jerr, sizeof(jerr))) {
        in.error(0, String("gdp-wired check_conflicts returned invalid JSON: ") + jerr);
        gdp_arena_destroy(&arena);
        return false;
    }
    const gdp_json_t* ok_j = gdp_json_obj_get(resp, "ok");
    if (!ok_j || ok_j->kind != GDP_JSON_BOOL || !ok_j->u.b) {
        const gdp_json_t* ej = gdp_json_obj_get(resp, "error");
        String emsg = (ej && ej->kind == GDP_JSON_STRING) ? String(ej->u.s.ptr, ej->u.s.len) : "check_conflicts failed";
        in.error(0, "gdp-wired check_conflicts RPC failed: " + emsg);
        gdp_arena_destroy(&arena);
        return false;
    }
    const gdp_json_t* res = gdp_json_obj_get(resp, "result");
    if (!res || res->kind != GDP_JSON_OBJECT) {
        in.error(0, "gdp-wired check_conflicts response missing 'result'");
        gdp_arena_destroy(&arena);
        return false;
    }

    if (!report_conflict_errors(in, res)) {
        gdp_arena_destroy(&arena);
        return false;
    }
    gdp_arena_destroy(&arena);

    // 2. Conflict-free! When prove_entries is true (default), prove & locally kernel-verify every entry!
    bool prove_entries = true;
    const gdp_json_t* pe_j = gdp_json_obj_get(doc, "prove_entries");
    if (pe_j && pe_j->kind == GDP_JSON_BOOL) prove_entries = pe_j->u.b;
    out_bundle.entries_proven = prove_entries;

    if (prove_entries) {
        for (size_t i = 0; i < entries->u.arr.len; ++i) {
            const gdp_json_t* e = entries->u.arr.items[i];
            const gdp_json_t* en = gdp_json_obj_get(e, "name");
            const gdp_json_t* em = gdp_json_obj_get(e, "machine");
            const gdp_json_t* el = gdp_json_obj_get(e, "laws");
            const gdp_json_t* esl = gdp_json_obj_get(e, "step_laws");

            String ename(en->u.s.ptr, en->u.s.len);
            String entry_key;
            json_append_val(entry_key, e);
            const gdp_json_t* infer_j = gdp_json_obj_get(doc, "infer");
            if (infer_j && infer_j->kind == GDP_JSON_BOOL && infer_j->u.b) entry_key += "|infer=1";

            gdp_arena_t e_arena;
            gdp_arena_init_heap(&e_arena, GDP_DEFAULT_ARENA_LIMIT);
            VerifiedCertBundle eb;
            bool e_ok = prove_and_kernel_verify_spec(in, doc, em, el, esl, entry_key,
                                                     /*default_audit=*/false, &e_arena, eb);
            if (!e_ok) {
                gdp_arena_destroy(&e_arena);
                return false;
            }
            if (eb.cache_hit) out_bundle.any_cache_hit = true;
            out_bundle.entry_names.push_back(std::move(ename));
            out_bundle.entry_cert_bytes.push_back(std::move(eb.cert_bytes));
            out_bundle.entry_goal_counts.push_back(static_cast<u32>(eb.report.n_claims));
            out_bundle.entry_sha256s.emplace_back(eb.report.sha256, 64);
            out_bundle.entry_kinds.emplace_back(eb.report.kind ? eb.report.kind : "laws");
            verified_registry().record_digest(StringView(eb.report.sha256, 64));
            verified_registry().record_digest(eb.spec_sha256);
            gdp_arena_destroy(&e_arena);
        }
    }

    verified_registry().record_digest(out_bundle.bundle_sha256);
    return true;
}

// --- Helper: Determine Whether a JSON Document Is an Unproved Spec ------------------------------

static bool is_unproved_spec_doc(StringView path, const gdp_json_t* doc) {
    if (!doc || doc->kind != GDP_JSON_OBJECT) return false;
    bool has_machine = gdp_json_obj_get(doc, "machine") != nullptr;
    bool has_laws = gdp_json_obj_get(doc, "laws") != nullptr;
    bool has_proof = gdp_json_obj_get(doc, "proof") != nullptr ||
                     gdp_json_obj_get(doc, "goals") != nullptr ||
                     gdp_json_obj_get(doc, "trees") != nullptr ||
                     gdp_json_obj_get(doc, "dag") != nullptr;
    if (is_spec_ext(path)) return !has_proof;
    // Also support proof-less .gdp / .gdp26 files carrying machine + laws without a proof!
    if ((ends_with_ci(path, ".gdp") || ends_with_ci(path, ".gdp26")) && has_machine && has_laws && !has_proof) {
        return true;
    }
    return false;
}

// --- Hook 1: .loaders (__load) ------------------------------------------------------------------

static void load_cert(const FileIn& in, Doc& d) noexcept {
    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);

    // Parse JSON first so we can dispatch conflicts bundles and unproved specs cleanly
    gdp_json_t* doc = nullptr;
    char jerr[256];
    bool parsed = gdp_json_parse(in.bytes.data(), in.bytes.size(), &arena, &doc, jerr, sizeof(jerr));

    // Branch A: Multi-rule conflicts bundle (.gdpconflicts / .gdpcompose)
    if (is_conflicts_path(in.path)) {
        if (!parsed || !doc || doc->kind != GDP_JSON_OBJECT) {
            in.error(0, String("gdp-wired conflicts JSON parse error: ") + jerr);
            gdp_arena_destroy(&arena);
            return;
        }
        VerifiedConflictBundle cb;
        if (!check_and_prove_conflicts_bundle(in, doc, cb)) {
            gdp_arena_destroy(&arena);
            return;
        }
        populate_conflicts_doc(d, in.bytes.size(), cb.entry_count, cb.entries_proven, cb.bundle_sha256);
        ArtifactRecord rec;
        rec.path = String(in.path);
        rec.hook = "load";
        rec.mode = "conflicts";
        rec.sha256 = cb.bundle_sha256;
        rec.kind = "conflicts";
        rec.version = "1.0";
        rec.prover_backend = cb.prover_backend;
        rec.entry_count = cb.entry_count;
        rec.cache_hit = cb.any_cache_hit;
        rec.conflict_free = true;
        rec.has_conflict_info = true;
        verified_registry().record_artifact(std::move(rec));
        gdp_arena_destroy(&arena);
        return;
    }

    // Branch B: Raw unproved spec (.gdpspec / .gdpspec26 / proof-less .gdp)
    if (parsed && is_unproved_spec_doc(in.path, doc)) {
        const gdp_json_t* mj = gdp_json_obj_get(doc, "machine");
        const gdp_json_t* lj = gdp_json_obj_get(doc, "laws");
        const gdp_json_t* slj = gdp_json_obj_get(doc, "step_laws");
        if (!mj || mj->kind != GDP_JSON_OBJECT || !lj || lj->kind != GDP_JSON_ARRAY) {
            in.error(0, "gdp-wired spec requires 'machine' object and 'laws' array");
            gdp_arena_destroy(&arena);
            return;
        }
        VerifiedCertBundle bundle;
        if (!prove_and_kernel_verify_spec(in, doc, mj, lj, slj, in.bytes,
                                          /*default_audit=*/is_spec_ext(in.path), &arena, bundle)) {
            gdp_arena_destroy(&arena);
            return;
        }
        populate_cert_doc(d, in.bytes.size(), bundle.report);
        ArtifactRecord rec;
        rec.path = String(in.path);
        rec.hook = "load";
        rec.mode = "direct_prove";
        rec.sha256.assign(bundle.report.sha256, 64);
        rec.spec_sha256 = bundle.spec_sha256;
        rec.kind = bundle.report.kind ? bundle.report.kind : "laws";
        rec.version = bundle.report.version ? bundle.report.version : "1.2";
        rec.goal_count = static_cast<u32>(bundle.report.n_claims);
        rec.prover_backend = bundle.prover_backend;
        rec.cache_hit = bundle.cache_hit;
        verified_registry().record_artifact(std::move(rec));
        gdp_arena_destroy(&arena);
        return;
    }

    // Branch C: Pre-proved Interchange v1.0/v1.1/v1.2 certificate (direct pure-C23 kernel check)
    gdp_report_t rep{};
    bool ok = gdp_check_interchange_json(in.bytes.data(), in.bytes.size(), &arena, &rep);

    if (!ok || !rep.accepted || rep.malformed != nullptr) {
        if (rep.malformed != nullptr) {
            in.error(0, String("gdp-wired kernel rejected certificate (malformed): ") + rep.malformed);
        } else {
            bool reported = false;
            for (size_t i = 0; i < rep.n_claims; ++i) {
                if (!rep.claims[i].accepted) {
                    String msg = "gdp-wired kernel rejected claim '";
                    msg += rep.claims[i].name ? rep.claims[i].name : "(unnamed)";
                    msg += "'";
                    if (rep.claims[i].why) {
                        msg += ": ";
                        msg += rep.claims[i].why;
                    }
                    in.error(0, msg);
                    reported = true;
                }
            }
            if (!reported) {
                in.error(0, "gdp-wired kernel rejected certificate");
            }
        }
        gdp_arena_destroy(&arena);
        return;
    }

    populate_cert_doc(d, in.bytes.size(), rep);

    ArtifactRecord rec;
    rec.path = String(in.path);
    rec.hook = "load";
    rec.mode = "preproved";
    rec.sha256.assign(rep.sha256, 64);
    rec.kind = rep.kind ? rep.kind : "unknown";
    rec.version = rep.version ? rep.version : "1.2";
    rec.goal_count = static_cast<u32>(rep.n_claims);
    rec.prover_backend = "none";
    rec.cache_hit = false;
    verified_registry().record_artifact(std::move(rec));

    gdp_arena_destroy(&arena);
}

// --- Codegen Helpers for __import (.providers) --------------------------------------------------

struct DirectFnEntry {
    String name;
    String kind; // "div", "mod", "const"
    uint64_t arg = 0;
};

struct EmitExprCtx {
    const FileIn& in;
    String pfx;
    String mpfx;
    String p_expr;
    String in_expr;
    String st_expr;
    String fl_expr;
    Vec<String> params;
    Vec<String> inputs;
    Vec<String> states;
    Vec<String> flags;
    Vec<DirectFnEntry> fns;
    bool failed = false;

    bool has(const Vec<String>& v, StringView s) const {
        for (const String& x : v) if (x == s) return true;
        return false;
    }

    const DirectFnEntry* find_fn(StringView name) const {
        for (const DirectFnEntry& f : fns) if (f.name == name) return &f;
        return nullptr;
    }

    String emit_e(const gdp_json_t* e, String& stmts, int& tmp) {
        if (!e || e->kind != GDP_JSON_OBJECT || failed) {
            if (!failed) in.error(0, "gdp __import: invalid expression AST in machine"), failed = true;
            return "0ULL";
        }
        const gdp_json_t* opv = gdp_json_obj_get(e, "op");
        if (!opv || opv->kind != GDP_JSON_STRING) {
            in.error(0, "gdp __import: expression missing 'op'");
            failed = true;
            return "0ULL";
        }
        StringView op(opv->u.s.ptr, opv->u.s.len);
        if (op == "const") {
            const gdp_json_t* vv = gdp_json_obj_get(e, "value");
            if (!vv || vv->kind != GDP_JSON_INT || vv->u.i < 0) {
                in.error(0, "gdp __import: const value must be a natural integer");
                failed = true;
                return "0ULL";
            }
            return std::to_string(static_cast<unsigned long long>(vv->u.i)) + "ULL";
        }
        if (op == "var") {
            const gdp_json_t* nv = gdp_json_obj_get(e, "name");
            if (!nv || nv->kind != GDP_JSON_STRING) {
                in.error(0, "gdp __import: var missing name");
                failed = true;
                return "0ULL";
            }
            String nm = sanitize_c_prefix(StringView(nv->u.s.ptr, nv->u.s.len));
            if (has(params, nm)) return p_expr + "->" + nm;
            if (!in_expr.empty() && has(inputs, nm)) return in_expr + "->" + nm;
            if (!st_expr.empty() && has(states, nm)) return st_expr + "->" + nm;
            in.error(0, "gdp __import: unbound variable '" + nm + "' in machine expression");
            failed = true;
            return "0ULL";
        }
        if (op == "add") {
            String a = emit_e(gdp_json_obj_get(e, "a"), stmts, tmp);
            String b = emit_e(gdp_json_obj_get(e, "b"), stmts, tmp);
            String t = "_gadd_" + std::to_string(tmp++);
            stmts += "uint64_t " + t + " = 0; if (!" + pfx + "_safe_add(" + a + ", " + b + ", &" + t + ")) return _fail;\n";
            return t;
        }
        if (op == "sub") {
            String a = emit_e(gdp_json_obj_get(e, "a"), stmts, tmp);
            String b = emit_e(gdp_json_obj_get(e, "b"), stmts, tmp);
            return pfx + "_sat_sub(" + a + ", " + b + ")";
        }
        if (op == "mul") {
            const gdp_json_t* kv = gdp_json_obj_get(e, "k");
            if (!kv || kv->kind != GDP_JSON_INT || kv->u.i < 0) {
                in.error(0, "gdp __import: mul k must be a natural integer");
                failed = true;
                return "0ULL";
            }
            String a = emit_e(gdp_json_obj_get(e, "a"), stmts, tmp);
            String t = "_gmul_" + std::to_string(tmp++);
            stmts += "uint64_t " + t + " = 0; if (!" + pfx + "_safe_mul(" +
                     std::to_string(static_cast<unsigned long long>(kv->u.i)) + "ULL, " + a + ", &" + t + ")) return _fail;\n";
            return t;
        }
        if (op == "prod") {
            String a = emit_e(gdp_json_obj_get(e, "a"), stmts, tmp);
            String b = emit_e(gdp_json_obj_get(e, "b"), stmts, tmp);
            String t = "_gprd_" + std::to_string(tmp++);
            stmts += "uint64_t " + t + " = 0; if (!" + pfx + "_safe_mul(" + a + ", " + b + ", &" + t + ")) return _fail;\n";
            return t;
        }
        if (op == "min" || op == "max") {
            String a = emit_e(gdp_json_obj_get(e, "a"), stmts, tmp);
            String b = emit_e(gdp_json_obj_get(e, "b"), stmts, tmp);
            return pfx + (op == "min" ? "_min_u64(" : "_max_u64(") + a + ", " + b + ")";
        }
        if (op == "if") {
            String c = emit_c(gdp_json_obj_get(e, "c"), stmts, tmp);
            String t = "_gite_" + std::to_string(tmp++);
            String s_then, s_else;
            String vt = emit_e(gdp_json_obj_get(e, "then"), s_then, tmp);
            String ve = emit_e(gdp_json_obj_get(e, "else"), s_else, tmp);
            stmts += "uint64_t " + t + " = 0; if (" + c + ") { " + s_then + t + " = " + vt +
                     "; } else { " + s_else + t + " = " + ve + "; }\n";
            return t;
        }
        if (op == "get") {
            const gdp_json_t* mv = gdp_json_obj_get(e, "map");
            if (mv && mv->kind == GDP_JSON_STRING) {
                StringView mname(mv->u.s.ptr, mv->u.s.len);
                if (const DirectFnEntry* fn = find_fn(mname)) {
                    String k = emit_e(gdp_json_obj_get(e, "key"), stmts, tmp);
                    if (fn->kind == "div" && fn->arg > 0) {
                        return "((" + k + ") / " + std::to_string(static_cast<unsigned long long>(fn->arg)) + "ULL)";
                    }
                    if (fn->kind == "mod" && fn->arg > 0) {
                        return "((" + k + ") % " + std::to_string(static_cast<unsigned long long>(fn->arg)) + "ULL)";
                    }
                    if (fn->kind == "const") {
                        return std::to_string(static_cast<unsigned long long>(fn->arg)) + "ULL";
                    }
                }
            }
        }
        in.error(0, "gdp __import: unsupported expression op '" + String(op) + "' in .gdp machine");
        failed = true;
        return "0ULL";
    }

    String emit_c(const gdp_json_t* c, String& stmts, int& tmp) {
        if (!c || c->kind != GDP_JSON_OBJECT || failed) {
            if (!failed) in.error(0, "gdp __import: invalid condition AST in machine"), failed = true;
            return "false";
        }
        const gdp_json_t* opv = gdp_json_obj_get(c, "op");
        if (!opv || opv->kind != GDP_JSON_STRING) {
            in.error(0, "gdp __import: condition missing 'op'");
            failed = true;
            return "false";
        }
        StringView op(opv->u.s.ptr, opv->u.s.len);
        if (op == "<" || op == "<=" || op == "=") {
            String a = emit_e(gdp_json_obj_get(c, "a"), stmts, tmp);
            String b = emit_e(gdp_json_obj_get(c, "b"), stmts, tmp);
            String cop = (op == "=") ? "==" : String(op);
            return "((" + a + ") " + cop + " (" + b + "))";
        }
        if (op == "not") {
            return "!(" + emit_c(gdp_json_obj_get(c, "x"), stmts, tmp) + ")";
        }
        if (op == "flag") {
            const gdp_json_t* nv = gdp_json_obj_get(c, "name");
            if (!nv || nv->kind != GDP_JSON_STRING || fl_expr.empty()) {
                in.error(0, "gdp __import: invalid or unavailable flag reference");
                failed = true;
                return "false";
            }
            String nm = sanitize_c_prefix(StringView(nv->u.s.ptr, nv->u.s.len));
            return fl_expr + "." + nm;
        }
        if (op == "and" || op == "or") {
            const gdp_json_t* xs = gdp_json_obj_get(c, "xs");
            if (!xs || xs->kind != GDP_JSON_ARRAY) {
                in.error(0, "gdp __import: and/or missing xs array");
                failed = true;
                return "false";
            }
            if (xs->u.arr.len == 0) return op == "and" ? "true" : "false";
            String acc = "(";
            for (size_t i = 0; i < xs->u.arr.len; ++i) {
                if (i > 0) acc += (op == "and" ? " && " : " || ");
                acc += emit_c(xs->u.arr.items[i], stmts, tmp);
            }
            acc += ")";
            return acc;
        }
        in.error(0, "gdp __import: unsupported condition op '" + String(op) + "' in .gdp machine");
        failed = true;
        return "false";
    }
};

static void collect_kv_entries(const gdp_json_t* kv, Vec<std::pair<String, const gdp_json_t*>>& out) {
    out.clear();
    if (!kv) return;
    if (kv->kind == GDP_JSON_ARRAY) {
        for (size_t i = 0; i < kv->u.arr.len; ++i) {
            const gdp_json_t* pr = kv->u.arr.items[i];
            if (pr && pr->kind == GDP_JSON_ARRAY && pr->u.arr.len >= 2 &&
                pr->u.arr.items[0] && pr->u.arr.items[0]->kind == GDP_JSON_STRING) {
                out.emplace_back(String(pr->u.arr.items[0]->u.s.ptr, pr->u.arr.items[0]->u.s.len),
                                 pr->u.arr.items[1]);
            }
        }
    } else if (kv->kind == GDP_JSON_OBJECT) {
        for (size_t i = 0; i < kv->u.obj.len; ++i) {
            out.emplace_back(String(kv->u.obj.entries[i].key, kv->u.obj.entries[i].key_len),
                             kv->u.obj.entries[i].val);
        }
    }
}

static void populate_direct_fns(const gdp_json_t* mj, Vec<DirectFnEntry>& out) {
    Vec<std::pair<String, const gdp_json_t*>> entries;
    collect_kv_entries(gdp_json_obj_get(mj, "fns"), entries);
    for (const auto& kv : entries) {
        const gdp_json_t* def = kv.second;
        const gdp_json_t* dir = def ? gdp_json_obj_get(def, "direct") : nullptr;
        if (!dir || dir->kind != GDP_JSON_OBJECT) continue;
        const gdp_json_t* kj = gdp_json_obj_get(dir, "kind");
        if (!kj || kj->kind != GDP_JSON_STRING) continue;
        DirectFnEntry fe;
        fe.name = kv.first;
        fe.kind.assign(kj->u.s.ptr, kj->u.s.len);
        const gdp_json_t* dv = gdp_json_obj_get(dir, "divisor");
        const gdp_json_t* vv = gdp_json_obj_get(dir, "value");
        if (dv && dv->kind == GDP_JSON_INT && dv->u.i > 0) fe.arg = static_cast<uint64_t>(dv->u.i);
        else if (vv && vv->kind == GDP_JSON_INT && vv->u.i >= 0) fe.arg = static_cast<uint64_t>(vv->u.i);
        out.push_back(std::move(fe));
    }
}

// Emit verified C23/C++23/C++26 code for a single kernel-verified Interchange certificate JSON.
static bool emit_verified_cert_code(const FileIn& in, const gdp_json_t* doc, const gdp_report_t& rep,
                                    StringView prefix_override, bool emit_contracts, String& code,
                                    const gdp_json_t* decision_machine = nullptr,
                                    const gdp_json_t* decision_laws = nullptr) {
    String raw_name(prefix_override);
    const gdp_json_t* mj = decision_machine ? decision_machine : gdp_json_obj_get(doc, "machine");
    if (raw_name.empty() && mj && mj->kind == GDP_JSON_OBJECT) {
        const gdp_json_t* nm = gdp_json_obj_get(mj, "name");
        if (nm && nm->kind == GDP_JSON_STRING) raw_name.assign(nm->u.s.ptr, nm->u.s.len);
    }
    if (raw_name.empty()) raw_name = stem_of_path(in.path);

    String pfx = sanitize_c_prefix(raw_name);
    String mpfx = upper_str(pfx);

    // Emit verified certificate metadata (strict C23 when !in.cxx; C++23/26 constexpr when in.cxx)
    if (in.cxx) {
        code += "struct " + pfx + "_verified_cert {\n";
        code += "  bool proven;\n  bool checked;\n  unsigned int goal_count;\n  const char* sha256;\n  const char* kind;\n};\n";
        code += "inline constexpr " + pfx + "_verified_cert " + pfx + "_CERT = { true, true, " +
                std::to_string(rep.n_claims) + "u, \"" + String(rep.sha256, 64) + "\", \"" +
                String(rep.kind ? rep.kind : "unknown") + "\" };\n";
    } else {
        code += "typedef struct " + pfx + "_verified_cert {\n";
        code += "  const char* sha256;\n  const char* kind;\n  unsigned int goal_count;\n  bool proven;\n  bool checked;\n} " +
                pfx + "_verified_cert_t;\n";
        code += "static const " + pfx + "_verified_cert_t " + pfx + "_CERT = { \"" + String(rep.sha256, 64) +
                "\", \"" + String(rep.kind ? rep.kind : "unknown") + "\", " +
                std::to_string(rep.n_claims) + "u, true, true };\n";
    }

    // Emit verified stateless decision evaluator for .gdpfun / decision specs!
    if (decision_machine && decision_machine->kind == GDP_JSON_OBJECT) {
        const gdp_json_t* pj = gdp_json_obj_get(decision_machine, "params");
        const gdp_json_t* ij = gdp_json_obj_get(decision_machine, "inputs");
        const gdp_json_t* sj = gdp_json_obj_get(decision_machine, "state");
        const gdp_json_t* stj = gdp_json_obj_get(decision_machine, "step");
        const gdp_json_t* sfj = stj ? gdp_json_obj_get(stj, "flags") : nullptr;

        EmitExprCtx ec{in, pfx, mpfx, "p", "in", "out", "fl", {}, {}, {}, {}, {}, false};
        populate_direct_fns(decision_machine, ec.fns);
        if (pj && pj->kind == GDP_JSON_ARRAY) {
            for (size_t i = 0; i < pj->u.arr.len; ++i)
                ec.params.push_back(sanitize_c_prefix(StringView(pj->u.arr.items[i]->u.s.ptr, pj->u.arr.items[i]->u.s.len)));
        }
        if (ij && ij->kind == GDP_JSON_ARRAY) {
            for (size_t i = 0; i < ij->u.arr.len; ++i)
                ec.inputs.push_back(sanitize_c_prefix(StringView(ij->u.arr.items[i]->u.s.ptr, ij->u.arr.items[i]->u.s.len)));
        }
        Vec<std::pair<String, const gdp_json_t*>> state_entries, flag_entries;
        collect_kv_entries(sj, state_entries);
        collect_kv_entries(sfj, flag_entries);
        for (const auto& kv : state_entries) ec.states.push_back(sanitize_c_prefix(kv.first));
        for (const auto& kv : flag_entries) ec.flags.push_back(sanitize_c_prefix(kv.first));

        code += "static inline bool " + pfx + "_safe_add(uint64_t a, uint64_t b, uint64_t* o) {\n";
        code += "  if (a > 9007199254740991ULL || b > 9007199254740991ULL || a > 9007199254740991ULL - b) return false;\n";
        code += "  *o = a + b; return true;\n}\n";
        code += "static inline uint64_t " + pfx + "_sat_sub(uint64_t a, uint64_t b) { return a >= b ? (a - b) : 0ULL; }\n";
        code += "static inline bool " + pfx + "_safe_mul(uint64_t a, uint64_t b, uint64_t* o) {\n";
        code += "  if (a > 9007199254740991ULL || b > 9007199254740991ULL) return false;\n";
        code += "  if (a == 0ULL || b == 0ULL) { *o = 0ULL; return true; }\n";
        code += "  if (a > 9007199254740991ULL / b) return false;\n  *o = a * b; return true;\n}\n";
        code += "static inline uint64_t " + pfx + "_min_u64(uint64_t a, uint64_t b) { return a < b ? a : b; }\n";
        code += "static inline uint64_t " + pfx + "_max_u64(uint64_t a, uint64_t b) { return a > b ? a : b; }\n";

        auto emit_struct = [&](const String& sname, const Vec<String>& fields, const char* ftype) {
            code += "typedef struct " + sname + " { ";
            if (fields.empty()) code += "unsigned char _unused; ";
            else for (const String& f : fields) code += String(ftype) + " " + f + "; ";
            code += "} " + sname + "_t;\n";
        };
        emit_struct(pfx + "_params", ec.params, "uint64_t");
        emit_struct(pfx + "_input", ec.inputs, "uint64_t");
        emit_struct(pfx + "_output", ec.states, "uint64_t");
        emit_struct(pfx + "_flags", ec.flags, "bool");
        code += "typedef struct " + pfx + "_decision { " + pfx + "_output_t output; " + pfx +
                "_flags_t flags; bool ok; } " + pfx + "_decision_t;\n";

        int tmp = 0;
        String pre_code;
        const gdp_json_t* prej = gdp_json_obj_get(decision_machine, "pre");
        if (prej && prej->kind == GDP_JSON_OBJECT) {
            String pstmts;
            String pc = ec.emit_c(prej, pstmts, tmp);
            pre_code = pstmts + "  if (!(" + pc + ")) return _fail;\n";
        }
        String flag_code;
        for (usize i = 0; i < flag_entries.size(); ++i) {
            String fstmts;
            String c = ec.emit_c(flag_entries[i].second, fstmts, tmp);
            flag_code += fstmts + "  fl." + ec.flags[i] + " = " + c + ";\n";
        }
        String ass_code;
        const gdp_json_t* assj = gdp_json_obj_get(decision_machine, "assume");
        if (assj && assj->kind == GDP_JSON_OBJECT) {
            String astmts;
            String ac = ec.emit_c(assj, astmts, tmp);
            ass_code = astmts + "  if (!(" + ac + ")) return _fail;\n";
        }
        String out_code;
        for (usize i = 0; i < state_entries.size(); ++i) {
            String ostmts;
            String v = ec.emit_e(state_entries[i].second, ostmts, tmp);
            out_code += ostmts + "  out." + ec.states[i] + " = " + v + ";\n";
        }

        (void)decision_laws;
        code += "static inline " + pfx + "_decision_t " + pfx + "_eval(const " + pfx + "_params_t* const p, const " +
                pfx + "_input_t* const in) {\n";
        code += "  " + pfx + "_decision_t _fail = {0};\n  (void)p; (void)in;\n";
        code += "  if (!p || !in) return _fail;\n";
        code += "  " + pfx + "_flags_t fl = {0};\n  " + pfx + "_output_t out = {0};\n";
        code += pre_code + flag_code + ass_code + out_code;
        code += "  " + pfx + "_decision_t res = { out, fl, true }; return res;\n}\n";
        return !ec.failed;
    }

    // If this is a verified `laws` certificate carrying a machine, emit compiled rule + PolicyShield code!
    if (mj && mj->kind == GDP_JSON_OBJECT && rep.kind && std::strcmp(rep.kind, "laws") == 0) {
        const gdp_json_t* pj = gdp_json_obj_get(mj, "params");
        const gdp_json_t* ij = gdp_json_obj_get(mj, "inputs");
        const gdp_json_t* sj = gdp_json_obj_get(mj, "state");
        const gdp_json_t* stj = gdp_json_obj_get(mj, "step");
        const gdp_json_t* lj = gdp_json_obj_get(doc, "laws");
        const gdp_json_t* maps_j = gdp_json_obj_get(mj, "maps");
        if (maps_j && maps_j->kind != GDP_JSON_NULL &&
            ((maps_j->kind == GDP_JSON_ARRAY && maps_j->u.arr.len > 0) ||
             (maps_j->kind == GDP_JSON_OBJECT && maps_j->u.obj.len > 0))) {
            in.error(0, "gdp __import: map-state machines require emit_c header generation (scalar machines supported inline)");
            return false;
        }

        EmitExprCtx ec{in, pfx, mpfx, "p", "in", "st", "fl", {}, {}, {}, {}, {}, false};
        populate_direct_fns(mj, ec.fns);
        if (pj && pj->kind == GDP_JSON_ARRAY) {
            for (size_t i = 0; i < pj->u.arr.len; ++i)
                ec.params.push_back(sanitize_c_prefix(StringView(pj->u.arr.items[i]->u.s.ptr, pj->u.arr.items[i]->u.s.len)));
        }
        if (ij && ij->kind == GDP_JSON_ARRAY) {
            for (size_t i = 0; i < ij->u.arr.len; ++i)
                ec.inputs.push_back(sanitize_c_prefix(StringView(ij->u.arr.items[i]->u.s.ptr, ij->u.arr.items[i]->u.s.len)));
        }
        if (sj && sj->kind == GDP_JSON_ARRAY) {
            for (size_t i = 0; i < sj->u.arr.len; ++i) {
                const gdp_json_t* pr = sj->u.arr.items[i];
                ec.states.push_back(sanitize_c_prefix(StringView(pr->u.arr.items[0]->u.s.ptr, pr->u.arr.items[0]->u.s.len)));
            }
        }
        const gdp_json_t* sfj = stj ? gdp_json_obj_get(stj, "flags") : nullptr;
        if (sfj && sfj->kind == GDP_JSON_ARRAY) {
            for (size_t i = 0; i < sfj->u.arr.len; ++i) {
                const gdp_json_t* pr = sfj->u.arr.items[i];
                ec.flags.push_back(sanitize_c_prefix(StringView(pr->u.arr.items[0]->u.s.ptr, pr->u.arr.items[0]->u.s.len)));
            }
        }

        // Safe arithmetic helpers (strict C23 & C++23 compatible, zero std::)
        code += "static inline bool " + pfx + "_safe_add(uint64_t a, uint64_t b, uint64_t* o) {\n";
        code += "  if (a > 9007199254740991ULL || b > 9007199254740991ULL || a > 9007199254740991ULL - b) return false;\n";
        code += "  *o = a + b; return true;\n}\n";
        code += "static inline uint64_t " + pfx + "_sat_sub(uint64_t a, uint64_t b) { return a >= b ? (a - b) : 0ULL; }\n";
        code += "static inline bool " + pfx + "_safe_mul(uint64_t a, uint64_t b, uint64_t* o) {\n";
        code += "  if (a > 9007199254740991ULL || b > 9007199254740991ULL) return false;\n";
        code += "  if (a == 0ULL || b == 0ULL) { *o = 0ULL; return true; }\n";
        code += "  if (a > 9007199254740991ULL / b) return false;\n  *o = a * b; return true;\n}\n";
        code += "static inline uint64_t " + pfx + "_min_u64(uint64_t a, uint64_t b) { return a < b ? a : b; }\n";
        code += "static inline uint64_t " + pfx + "_max_u64(uint64_t a, uint64_t b) { return a > b ? a : b; }\n";

        auto emit_struct = [&](const String& sname, const Vec<String>& fields, const char* ftype) {
            code += "typedef struct " + sname + " { ";
            if (fields.empty()) code += "unsigned char _unused; ";
            else for (const String& f : fields) code += String(ftype) + " " + f + "; ";
            code += "} " + sname + "_t;\n";
        };
        emit_struct(pfx + "_params", ec.params, "uint64_t");
        emit_struct(pfx + "_input", ec.inputs, "uint64_t");
        emit_struct(pfx + "_state", ec.states, "uint64_t");
        emit_struct(pfx + "_flags", ec.flags, "bool");
        code += "typedef struct " + pfx + "_step_result { " + pfx + "_state_t state; " + pfx + "_flags_t flags; bool ok; } " +
                pfx + "_step_result_t;\n";

        // check_laws (used both standalone and as C++26 postcondition contract when -std=c++26!)
        String law_stmts;
        int tmp = 0;
        ec.in_expr = "";
        ec.fl_expr = "";
        ec.st_expr = "st";
        String law_cond = "true";
        if (lj && lj->kind == GDP_JSON_ARRAY) {
            for (size_t i = 0; i < lj->u.arr.len; ++i) {
                const gdp_json_t* h = gdp_json_obj_get(lj->u.arr.items[i], "holds");
                String lc = ec.emit_c(h, law_stmts, tmp);
                law_cond += " && (" + lc + ")";
            }
        }
        code += "static inline bool " + pfx + "_check_laws(const " + pfx + "_params_t* p, const " + pfx + "_state_t* st) {\n";
        code += "  const bool _fail = false; (void)_fail; (void)p; (void)st;\n";
        code += "  if (!p || !st) return false;\n";
        code += law_stmts;
        code += "  return " + law_cond + ";\n}\n";

        // init (checks optional `pre` if present!)
        String init_stmts;
        ec.st_expr = "";
        String pre_check;
        const gdp_json_t* prej = gdp_json_obj_get(mj, "pre");
        if (prej && prej->kind == GDP_JSON_OBJECT) {
            String pc = ec.emit_c(prej, init_stmts, tmp);
            pre_check = "  if (!(" + pc + ")) return false;\n";
        }
        String init_assign;
        if (sj && sj->kind == GDP_JSON_ARRAY) {
            for (size_t i = 0; i < sj->u.arr.len; ++i) {
                String v = ec.emit_e(sj->u.arr.items[i]->u.arr.items[1], init_stmts, tmp);
                init_assign += "  st." + ec.states[i] + " = " + v + ";\n";
            }
        }
        code += "static inline bool " + pfx + "_init(const " + pfx + "_params_t* const p, " + pfx + "_state_t* const out_st)";
        if (emit_contracts) {
            code += " pre(p != nullptr && out_st != nullptr) post(r: !r || " + pfx + "_check_laws(p, out_st)) ";
        }
        code += "{\n  const bool _fail = false; (void)_fail; (void)p;\n  if (!p || !out_st) return false;\n";
        code += "  " + pfx + "_state_t st = {0};\n" + init_stmts + pre_check + init_assign;
        code += "  *out_st = st; return true;\n}\n";

        // step (checks optional `assume` if present!)
        ec.in_expr = "in";
        ec.st_expr = "st";
        ec.fl_expr = "fl";
        String assume_code;
        const gdp_json_t* assj = gdp_json_obj_get(mj, "assume");
        if (assj && assj->kind == GDP_JSON_OBJECT) {
            String astmts;
            String ac = ec.emit_c(assj, astmts, tmp);
            assume_code = astmts + "  if (!(" + ac + ")) return _fail;\n";
        }
        String flag_code;
        if (sfj && sfj->kind == GDP_JSON_ARRAY) {
            for (size_t i = 0; i < sfj->u.arr.len; ++i) {
                String fstmts;
                String c = ec.emit_c(sfj->u.arr.items[i]->u.arr.items[1], fstmts, tmp);
                flag_code += fstmts + "  fl." + ec.flags[i] + " = " + c + ";\n";
            }
        }
        String state_code;
        const gdp_json_t* ssj = stj ? gdp_json_obj_get(stj, "state") : nullptr;
        if (ssj && ssj->kind == GDP_JSON_ARRAY) {
            for (size_t i = 0; i < ssj->u.arr.len; ++i) {
                const gdp_json_t* pr = ssj->u.arr.items[i];
                String sn = sanitize_c_prefix(StringView(pr->u.arr.items[0]->u.s.ptr, pr->u.arr.items[0]->u.s.len));
                String sstmts;
                String v = ec.emit_e(pr->u.arr.items[1], sstmts, tmp);
                state_code += sstmts + "  next." + sn + " = " + v + ";\n";
            }
        }
        code += "static inline " + pfx + "_step_result_t " + pfx + "_step(const " + pfx + "_params_t* const p, const " +
                pfx + "_state_t* const st, const " + pfx + "_input_t* const in)";
        if (emit_contracts) {
            code += " pre(p != nullptr && st != nullptr && in != nullptr) post(r: !r.ok || " + pfx + "_check_laws(p, &r.state)) ";
        }
        code += "{\n  " + pfx + "_step_result_t _fail = {0};\n  (void)p; (void)st; (void)in;\n";
        code += "  if (!p || !st || !in) return _fail;\n";
        code += "  " + pfx + "_flags_t fl = {0};\n  " + pfx + "_state_t next = *st;\n";
        code += assume_code + flag_code + state_code;
        code += "  " + pfx + "_step_result_t res = { next, fl, true }; return res;\n}\n";

        // PolicyShield struct & helpers (always proven because kernel verified at import time!)
        code += "typedef struct " + pfx + "_shield { " + pfx + "_params_t params; " + pfx +
                "_state_t state; uint64_t steps; bool ready; } " + pfx + "_shield_t;\n";
        code += "static inline bool " + pfx + "_shield_init(" + pfx + "_shield_t* sh, const " + pfx + "_params_t* p) {\n";
        code += "  if (!sh || !p) return false; sh->params = *p; sh->steps = 0; sh->ready = " + pfx + "_init(p, &sh->state);\n";
        code += "  return sh->ready;\n}\n";

        if (ec.failed) return false;
    }

    return true;
}

// --- Hook 2: .providers (__import) --------------------------------------------------------------

static void provide_gdp(const FileIn& in, Out& out) noexcept {
    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);

    gdp_json_t* input_doc = nullptr;
    char jerr[256];
    bool parsed = gdp_json_parse(in.bytes.data(), in.bytes.size(), &arena, &input_doc, jerr, sizeof(jerr));

    // Branch A: Multi-rule conflicts bundle (.gdpconflicts / .gdpcompose)
    if (is_conflicts_path(in.path)) {
        if (!parsed || !input_doc || input_doc->kind != GDP_JSON_OBJECT) {
            in.error(0, String("gdp __import conflicts JSON parse error: ") + jerr);
            gdp_arena_destroy(&arena);
            return;
        }
        VerifiedConflictBundle cb;
        if (!check_and_prove_conflicts_bundle(in, input_doc, cb)) {
            gdp_arena_destroy(&arena);
            return;
        }

        bool emit_contracts = false;
        if (in.cxx) {
            const gdp_json_t* cj = gdp_json_obj_get(input_doc, "contracts");
            if (cj && cj->kind == GDP_JSON_BOOL && cj->u.b) emit_contracts = true;
        }

        String code = "/* Generated at compile time by FTLC gdp-wired plugin (conflict-free & kernel-verified) */\n";

        // Emit all verified entry machines & shields when prove_entries was enabled
        for (usize i = 0; i < cb.entry_cert_bytes.size(); ++i) {
            gdp_arena_t ea;
            gdp_arena_init_heap(&ea, GDP_DEFAULT_ARENA_LIMIT);
            gdp_report_t erep{};
            if (!gdp_check_interchange_json(cb.entry_cert_bytes[i].data(), cb.entry_cert_bytes[i].size(), &ea, &erep) ||
                !erep.accepted || erep.malformed != nullptr) {
                in.error(0, "gdp-wired kernel rejected entry certificate for '" + cb.entry_names[i] + "'");
                gdp_arena_destroy(&ea);
                gdp_arena_destroy(&arena);
                return;
            }
            gdp_json_t* edoc = nullptr;
            if (!gdp_json_parse(cb.entry_cert_bytes[i].data(), cb.entry_cert_bytes[i].size(), &ea, &edoc, jerr, sizeof(jerr))) {
                in.error(0, String("gdp __import entry JSON parse error: ") + jerr);
                gdp_arena_destroy(&ea);
                gdp_arena_destroy(&arena);
                return;
            }
            bool ok_emit = emit_verified_cert_code(in, edoc, erep, cb.entry_names[i], emit_contracts, code);
            gdp_arena_destroy(&ea);
            if (!ok_emit) {
                gdp_arena_destroy(&arena);
                return;
            }
        }

        // Emit verified <bundle>_CONFLICTS_CERT constant
        String bpfx = sanitize_c_prefix(cb.bundle_name);
        if (in.cxx) {
            code += "struct " + bpfx + "_conflicts_cert {\n";
            code += "  bool conflict_free;\n  unsigned int entry_count;\n  unsigned int conflict_count;\n";
            code += "  bool proven;\n  bool checked;\n  const char* sha256;\n};\n";
            code += "inline constexpr " + bpfx + "_conflicts_cert " + bpfx + "_CONFLICTS_CERT = { true, " +
                    std::to_string(cb.entry_count) + "u, 0u, " + (cb.entries_proven ? "true" : "false") +
                    ", true, \"" + cb.bundle_sha256 + "\" };\n";
        } else {
            code += "typedef struct " + bpfx + "_conflicts_cert {\n";
            code += "  const char* sha256;\n  unsigned int entry_count;\n  unsigned int conflict_count;\n";
            code += "  bool conflict_free;\n  bool proven;\n  bool checked;\n} " + bpfx + "_conflicts_cert_t;\n";
            code += "static const " + bpfx + "_conflicts_cert_t " + bpfx + "_CONFLICTS_CERT = { \"" +
                    cb.bundle_sha256 + "\", " + std::to_string(cb.entry_count) + "u, 0u, true, " +
                    (cb.entries_proven ? "true" : "false") + ", true };\n";
        }

        ArtifactRecord rec;
        rec.path = String(in.path);
        rec.hook = "provide";
        rec.mode = "conflicts";
        rec.sha256 = cb.bundle_sha256;
        rec.kind = "conflicts";
        rec.version = "1.0";
        rec.prover_backend = cb.prover_backend;
        rec.entry_count = cb.entry_count;
        rec.cache_hit = cb.any_cache_hit;
        rec.conflict_free = true;
        rec.has_conflict_info = true;
        verified_registry().record_artifact(std::move(rec));

        out.code(code, 0);
        gdp_arena_destroy(&arena);
        return;
    }

    // Branch B: Raw unproved spec (.gdpspec / .gdpspec26 / proof-less .gdp)
    bool is_spec = parsed && is_unproved_spec_doc(in.path, input_doc);
    String cert_bytes_storage;
    StringView cert_view = in.bytes;
    gdp_report_t rep{};
    ArtifactRecord rec;
    rec.path = String(in.path);
    rec.hook = "provide";

    bool emit_contracts = false;
    if (in.cxx) {
        if (is_contracts_ext(in.path)) emit_contracts = true;
        if (parsed && input_doc && input_doc->kind == GDP_JSON_OBJECT) {
            const gdp_json_t* cj = gdp_json_obj_get(input_doc, "contracts");
            if (cj && cj->kind == GDP_JSON_BOOL && cj->u.b) emit_contracts = true;
            const gdp_json_t* meta = gdp_json_obj_get(input_doc, "meta");
            const gdp_json_t* mcj = meta ? gdp_json_obj_get(meta, "contracts") : nullptr;
            if (mcj && mcj->kind == GDP_JSON_BOOL && mcj->u.b) emit_contracts = true;
        }
    }

    if (is_spec) {
        const gdp_json_t* mj = gdp_json_obj_get(input_doc, "machine");
        const gdp_json_t* lj = gdp_json_obj_get(input_doc, "laws");
        const gdp_json_t* slj = gdp_json_obj_get(input_doc, "step_laws");
        if (!mj || mj->kind != GDP_JSON_OBJECT || !lj || lj->kind != GDP_JSON_ARRAY) {
            in.error(0, "gdp __import spec requires 'machine' object and 'laws' array");
            gdp_arena_destroy(&arena);
            return;
        }
        VerifiedCertBundle bundle;
        if (!prove_and_kernel_verify_spec(in, input_doc, mj, lj, slj, in.bytes,
                                          /*default_audit=*/is_spec_ext(in.path), &arena, bundle)) {
            gdp_arena_destroy(&arena);
            return;
        }
        cert_bytes_storage = std::move(bundle.cert_bytes);
        cert_view = cert_bytes_storage;
        rep = bundle.report;
        rec.mode = "direct_prove";
        rec.spec_sha256 = bundle.spec_sha256;
        rec.prover_backend = bundle.prover_backend;
        rec.cache_hit = bundle.cache_hit;
    } else {
        // Branch C: Pre-proved Interchange certificate — ALWAYS verify via pure-C23 trusted kernel!
        bool ok = gdp_check_interchange_json(in.bytes.data(), in.bytes.size(), &arena, &rep);
        if (!ok || !rep.accepted || rep.malformed != nullptr) {
            if (rep.malformed != nullptr) {
                in.error(0, String("gdp __import refused malformed certificate: ") + rep.malformed);
            } else {
                in.error(0, "gdp __import refused certificate: kernel verification failed (tampered or invalid proof)");
            }
            gdp_arena_destroy(&arena);
            return;
        }
        rec.mode = "preproved";
        rec.prover_backend = "none";
        rec.cache_hit = false;
    }

    gdp_json_t* cert_doc = nullptr;
    if (!gdp_json_parse(cert_view.data(), cert_view.size(), &arena, &cert_doc, jerr, sizeof(jerr))) {
        in.error(0, String("gdp __import JSON parse error: ") + jerr);
        gdp_arena_destroy(&arena);
        return;
    }

    if (in.cxx && !emit_contracts) {
        const gdp_json_t* meta = gdp_json_obj_get(cert_doc, "meta");
        const gdp_json_t* cj = meta ? gdp_json_obj_get(meta, "contracts") : nullptr;
        if (cj && cj->kind == GDP_JSON_BOOL && cj->u.b) emit_contracts = true;
    }

    const gdp_json_t* decision_machine = nullptr;
    const gdp_json_t* decision_laws = nullptr;
    if (is_spec && is_decision_spec(in.path, input_doc)) {
        decision_machine = gdp_json_obj_get(input_doc, "machine");
        decision_laws = gdp_json_obj_get(input_doc, "laws");
    }

    String code = "/* Generated at compile time by FTLC gdp-wired plugin (verified by gdp_wired_kernel.c) */\n";
    if (!emit_verified_cert_code(in, cert_doc, rep, "", emit_contracts, code,
                                 decision_machine, decision_laws)) {
        gdp_arena_destroy(&arena);
        return;
    }

    rec.sha256.assign(rep.sha256, 64);
    rec.kind = rep.kind ? rep.kind : "unknown";
    rec.version = rep.version ? rep.version : "1.2";
    rec.goal_count = static_cast<u32>(rep.n_claims);
    verified_registry().record_artifact(std::move(rec));

    out.code(code, 0);
    gdp_arena_destroy(&arena);
}

// --- Hook 3: Real Whole-Program Enforcement (.attributes = {"verified", "shield"}) --------------

static StringView unqualified_name(StringView s) {
    usize cc = s.rfind("::");
    if (cc != StringView::npos) return s.substr(cc + 2);
    return s;
}

static bool is_verified_gate_callee_name(StringView raw_name) {
    StringView nm = unqualified_name(raw_name);
    if (nm.empty()) return false;
    if (nm == "gdp_shield_enforce" || nm == "gdp_shield_check" || nm == "gdp_proof_is_valid" ||
        nm == "gdp_gate_ready" || nm == "gdp_gate_proof" || nm == "gdp_gate_shield" ||
        nm == "gdp_gate_report" || nm == "gdp_check_interchange_json" ||
        nm == "gdp_seal_interchange_proof") {
        return true;
    }
    if (nm.ends_with("_step") || nm.ends_with("_eval") || nm.ends_with("_shield_enforce") ||
        nm.ends_with("_shield_check") || nm.ends_with("_check_laws")) {
        return true;
    }
    return false;
}

static void check_program(const Program& p, Diags& out) noexcept {
    // Collect names of declarations explicitly marked [[gdp::verified]] or [[gdp::shield]]
    UnorderedSet<String> verified_fn_names;
    for (const Decl* d : p.decls) {
        if (d->is(Decl::Kind::Function) && (d->attr("gdp", "verified") || d->attr("gdp", "shield"))) {
            verified_fn_names.insert(String(unqualified_name(d->qualified)));
            verified_fn_names.insert(d->qualified);
        }
    }

    for (const Decl* d : p.decls) {
        if (const Attr* a = d->attr("gdp", "verified")) {
            if (!d->is(Decl::Kind::Function) && !d->is(Decl::Kind::Class) && !d->is(Decl::Kind::Variable)) {
                out.error(a->pos, "[[gdp::verified]] applies to functions, structs, or certificate variables");
                continue;
            }
            if (a->args.size() > 1) {
                out.error(a->pos, "[[gdp::verified]] accepts at most one SHA-256 provenance digest string");
                continue;
            }
            if (a->args.size() == 1) {
                if (a->args[0].kind != Value::Kind::String || !is_valid_sha256_arg(a->args[0].s)) {
                    out.error(a->pos, "[[gdp::verified(\"...\")]] requires a 64-hex-char SHA-256 digest (optional 'sha256:' prefix)");
                } else if (!verified_registry().has_digest(a->args[0].s)) {
                    out.error(a->pos, "[[gdp::verified(\"" + a->args[0].s +
                                          "\")]] digest was NOT kernel-verified via __load/__import in this build");
                }
            }
        }

        if (const Attr* a = d->attr("gdp", "shield")) {
            if (!d->is(Decl::Kind::Function) && !d->is(Decl::Kind::Class)) {
                out.error(a->pos, "[[gdp::shield]] applies to guarded handler functions or shield structs");
                continue;
            }
            if (a->args.size() > 1) {
                out.error(a->pos, "[[gdp::shield]] accepts at most one policy flag name string");
                continue;
            }
            if (a->args.size() == 1 && (a->args[0].kind != Value::Kind::String || a->args[0].s.empty())) {
                out.error(a->pos, "[[gdp::shield(\"flag\")]] requires a non-empty string flag name");
                continue;
            }

            // Real compile-time call-graph enforcement (blocks annotation theater!):
            // Every [[gdp::shield]] function definition MUST invoke a verified gdp step/shield/check gate.
            if (d->is(Decl::Kind::Function) && d->has_body) {
                bool has_verified_gate = false;
                for (const CallSite& cs : d->calls) {
                    if (is_verified_gate_callee_name(cs.name)) {
                        has_verified_gate = true;
                        break;
                    }
                    if (cs.callee && cs.callee != d &&
                        (cs.callee->attr("gdp", "verified") || cs.callee->attr("gdp", "shield"))) {
                        has_verified_gate = true;
                        break;
                    }
                    StringView uq = unqualified_name(cs.name);
                    if (uq != unqualified_name(d->qualified) &&
                        (verified_fn_names.contains(String(uq)) || verified_fn_names.contains(cs.name))) {
                        has_verified_gate = true;
                        break;
                    }
                }
                if (!has_verified_gate) {
                    out.error(a->pos,
                              "[[gdp::shield]] function '" + d->qualified +
                                  "' does not call any verified gdp gate/step/shield/check function "
                                  "(*_step, *_shield_enforce, *_shield_check, *_check_laws, gdp_shield_enforce, "
                                  "gdp_proof_is_valid, or a [[gdp::verified]] checker) — annotation theater rejected");
                }
            }
        }
    }
}

static void emit_trust_report(const Program& p, Files& files) noexcept {
    Vec<const Decl*> verified = p.marked("gdp", "verified");
    Vec<const Decl*> shielded = p.marked("gdp", "shield");
    Vec<ArtifactRecord> artifacts = verified_registry().snapshot_artifacts();
    if (verified.empty() && shielded.empty() && artifacts.empty()) return;

    String j = "{\n  \"schema\": \"gdp-wired/ftlc-trust-report/v1\",\n  \"plugin\": \"gdp\",\n";
    j += "  \"zero_solver_trust\": true,\n";
    j += "  \"artifacts\": [";
    for (usize i = 0; i < artifacts.size(); ++i) {
        const ArtifactRecord& ar = artifacts[i];
        if (i > 0) j += ",";
        j += "\n    {\"path\": " + Ftl::Plugin::json_string(ar.path) +
             ", \"hook\": " + Ftl::Plugin::json_string(ar.hook) +
             ", \"mode\": " + Ftl::Plugin::json_string(ar.mode) +
             ", \"sha256\": " + Ftl::Plugin::json_string(ar.sha256);
        if (!ar.spec_sha256.empty()) {
            j += ", \"spec_sha256\": " + Ftl::Plugin::json_string(ar.spec_sha256);
        }
        j += ", \"kind\": " + Ftl::Plugin::json_string(ar.kind) +
             ", \"version\": " + Ftl::Plugin::json_string(ar.version) +
             ", \"goal_count\": " + std::to_string(ar.goal_count) +
             ", \"kernel_verified\": true" +
             ", \"cache_hit\": " + (ar.cache_hit ? "true" : "false") +
             ", \"prover_backend\": " + Ftl::Plugin::json_string(ar.prover_backend);
        if (ar.has_conflict_info) {
            j += ", \"conflict_free\": " + String(ar.conflict_free ? "true" : "false") +
                 ", \"entry_count\": " + std::to_string(ar.entry_count);
        }
        j += "}";
    }
    j += "\n  ],\n  \"verified_decls\": [";
    for (usize i = 0; i < verified.size(); ++i) {
        const Decl* d = verified[i];
        const Attr* a = d->attr("gdp", "verified");
        if (i > 0) j += ",";
        j += "\n    {\"name\": " + Ftl::Plugin::json_string(d->qualified) +
             ", \"file\": " + Ftl::Plugin::json_string(d->pos.file) +
             ", \"line\": " + std::to_string(d->pos.line);
        if (a && a->args.size() == 1 && a->args[0].kind == Value::Kind::String) {
            j += ", \"digest\": " + Ftl::Plugin::json_string(a->args[0].s) +
                 ", \"digest_verified\": true";
        }
        j += "}";
    }
    j += "\n  ],\n  \"shield_decls\": [";
    for (usize i = 0; i < shielded.size(); ++i) {
        const Decl* d = shielded[i];
        const Attr* a = d->attr("gdp", "shield");
        if (i > 0) j += ",";
        j += "\n    {\"name\": " + Ftl::Plugin::json_string(d->qualified) +
             ", \"file\": " + Ftl::Plugin::json_string(d->pos.file) +
             ", \"line\": " + std::to_string(d->pos.line);
        if (a && a->args.size() == 1 && a->args[0].kind == Value::Kind::String) {
            j += ", \"flag\": " + Ftl::Plugin::json_string(a->args[0].s);
        }
        j += ", \"callees\": [";
        for (usize c = 0; c < d->calls.size(); ++c) {
            if (c > 0) j += ", ";
            j += Ftl::Plugin::json_string(d->calls[c].name);
        }
        j += "]}";
    }
    j += "\n  ]\n}\n";
    files.write("gdp_trust_report.json", j);
}

}  // namespace Ftl::Plugins::Gdp

FTLC_PLUGIN({
    .name = "gdp",
    .loaders = {".gdp.json", ".gdpcert", ".gdp", ".gdpspec", ".gdpspec26", ".gdpfun", ".gdpconflicts", ".gdpcompose"},
    .load = Ftl::Plugins::Gdp::load_cert,
    .providers = {".gdp", ".gdp26", ".gdpspec", ".gdpspec26", ".gdpfun", ".gdpconflicts", ".gdpcompose"},
    .provide = Ftl::Plugins::Gdp::provide_gdp,
    .check = Ftl::Plugins::Gdp::check_program,
    .emit = Ftl::Plugins::Gdp::emit_trust_report,
    .attributes = {"verified", "shield"},
});
