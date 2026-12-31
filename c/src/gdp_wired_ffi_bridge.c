/*
 * gdp_wired_ffi_bridge.c — Optional Zero-Transport-Trust FFI Bridge to libgdp_wired_ffi.{so,dylib}
 *                          with Pure-Static CLI Fallback Mode.
 *
 * Strictly obeys FTLC `-fdlopen` ABI & dual-heap rules (docs/shared-libraries.md):
 *   1. Uses ONLY the 3 scalar/pointer C-ABI symbols:
 *        - uint8_t *gdp_wired_alloc(size_t len)
 *        - void     gdp_wired_free(uint8_t *ptr, size_t len)
 *        - uint8_t *gdp_wired_call(const uint8_t *req, size_t req_len, size_t *out_len)
 *      Zero structs by value, zero callbacks.
 *   2. Strict heap separation: every buffer allocated by libgdp_wired_ffi is freed ONLY by
 *      libgdp_wired_ffi's own `gdp_wired_free`. Every caller-facing buffer is allocated by the
 *      host libc `malloc` and freed by host `free`.
 *   3. Zero Transport Trust: `gdp_bridge_prove_and_verify_rule` and `gdp_bridge_verify_document`
 *      NEVER trust `"proven": true` or `"accepted": true` from the FFI library or CLI. Every
 *      certificate is ALWAYS re-verified locally by pure-C23 `gdp_seal_interchange_proof`
 *      (`gdp_wired_kernel.c`)!
 *   4. Pure-static production builds: compile with `-DGDP_WIRED_NO_DLOPEN` (or on WASI) to strip
 *      `<dlfcn.h>` completely while keeping `gdp_bridge_open_cli` available.
 */

#include "gdp_wired.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if !defined(GDP_WIRED_NO_DLOPEN) && !defined(__wasi__) && (defined(__linux__) || defined(__APPLE__) || defined(__unix__))
#define GDP_HAVE_DLOPEN 1
#include <dlfcn.h>
#else
#define GDP_HAVE_DLOPEN 0
#endif

typedef uint8_t *(*ffi_alloc_fn)(size_t len);
typedef void (*ffi_free_fn)(uint8_t *ptr, size_t len);
typedef uint8_t *(*ffi_call_fn)(const uint8_t *req_ptr, size_t req_len, size_t *out_len);

struct gdp_bridge {
    gdp_bridge_mode_t mode;
    void *dl_handle;
    ffi_alloc_fn fn_alloc;
    ffi_free_fn fn_free;
    ffi_call_fn fn_call;
    char *cli_path;
};

static void set_err(char *err_buf, size_t err_cap, const char *msg) {
    if (err_buf && err_cap > 0) {
        snprintf(err_buf, err_cap, "%s", msg ? msg : "unknown error");
    }
}

gdp_bridge_t *gdp_bridge_open_dlopen(const char *lib_path, char *err_buf, size_t err_cap) {
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
#if !GDP_HAVE_DLOPEN
    (void)lib_path;
    set_err(err_buf, err_cap, "dlopen disabled in pure-static build (-DGDP_WIRED_NO_DLOPEN or unsupported platform)");
    return NULL;
#else
    if (!lib_path || !lib_path[0]) {
        set_err(err_buf, err_cap, "lib_path must be non-empty");
        return NULL;
    }
    void *handle = dlopen(lib_path, RTLD_NOW);
    if (!handle) {
        const char *dle = dlerror();
        set_err(err_buf, err_cap, dle ? dle : "dlopen failed (hint: on Linux FTLC requires -fdlopen)");
        return NULL;
    }
    /* ISO C forbids direct void* -> function pointer cast without union/memcpy under -Wpedantic */
    void *s_alloc = dlsym(handle, "gdp_wired_alloc");
    void *s_free  = dlsym(handle, "gdp_wired_free");
    void *s_call  = dlsym(handle, "gdp_wired_call");
    if (!s_alloc || !s_free || !s_call) {
        dlclose(handle);
        set_err(err_buf, err_cap, "shared library missing gdp_wired_alloc/gdp_wired_free/gdp_wired_call symbols");
        return NULL;
    }
    gdp_bridge_t *b = (gdp_bridge_t *)calloc(1, sizeof(gdp_bridge_t));
    if (!b) {
        dlclose(handle);
        set_err(err_buf, err_cap, "out of memory");
        return NULL;
    }
    b->mode = GDP_BRIDGE_MODE_DLOPEN;
    b->dl_handle = handle;
    memcpy(&b->fn_alloc, &s_alloc, sizeof(b->fn_alloc));
    memcpy(&b->fn_free, &s_free, sizeof(b->fn_free));
    memcpy(&b->fn_call, &s_call, sizeof(b->fn_call));
    return b;
#endif
}

gdp_bridge_t *gdp_bridge_open_cli(const char *cli_path, char *err_buf, size_t err_cap) {
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!cli_path || !cli_path[0]) {
        set_err(err_buf, err_cap, "cli_path must be non-empty");
        return NULL;
    }
    /* Reject shell metacharacters so CLI fallback cannot be shell-injected */
    for (const char *p = cli_path; *p; p++) {
        char c = *p;
        if (c == ';' || c == '|' || c == '&' || c == '$' || c == '`' || c == '\'' || c == '"' || c == '\n' || c == '\r') {
            set_err(err_buf, err_cap, "cli_path contains forbidden shell metacharacter");
            return NULL;
        }
    }
    gdp_bridge_t *b = (gdp_bridge_t *)calloc(1, sizeof(gdp_bridge_t));
    if (!b) {
        set_err(err_buf, err_cap, "out of memory");
        return NULL;
    }
    size_t n = strlen(cli_path);
    b->cli_path = (char *)malloc(n + 1u);
    if (!b->cli_path) {
        free(b);
        set_err(err_buf, err_cap, "out of memory");
        return NULL;
    }
    memcpy(b->cli_path, cli_path, n + 1u);
    b->mode = GDP_BRIDGE_MODE_STATIC_CLI;
    return b;
}

void gdp_bridge_close(gdp_bridge_t *bridge) {
    if (!bridge) return;
#if GDP_HAVE_DLOPEN
    if (bridge->dl_handle) dlclose(bridge->dl_handle);
#endif
    free(bridge->cli_path);
    free(bridge);
}

gdp_bridge_mode_t gdp_bridge_mode(const gdp_bridge_t *bridge) {
    return bridge ? bridge->mode : GDP_BRIDGE_MODE_STATIC_CLI;
}

char *gdp_bridge_raw_call(gdp_bridge_t *bridge, const char *req_json, size_t req_len,
                          size_t *out_len, char *err_buf, size_t err_cap) {
    if (out_len) *out_len = 0;
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || (!req_json && req_len > 0)) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_raw_call");
        return NULL;
    }

    if (bridge->mode == GDP_BRIDGE_MODE_DLOPEN) {
        /* Allocate request buffer on the Rust library's heap and free it on the Rust library's heap! */
        uint8_t *rust_req = NULL;
        if (req_len > 0) {
            rust_req = bridge->fn_alloc(req_len);
            if (!rust_req) {
                set_err(err_buf, err_cap, "gdp_wired_alloc failed");
                return NULL;
            }
            memcpy(rust_req, req_json, req_len);
        }
        size_t resp_len = 0;
        uint8_t *rust_resp = bridge->fn_call(rust_req, req_len, &resp_len);
        if (rust_req) bridge->fn_free(rust_req, req_len);

        if (!rust_resp || resp_len == 0) {
            if (rust_resp) bridge->fn_free(rust_resp, resp_len);
            set_err(err_buf, err_cap, "gdp_wired_call returned empty response");
            return NULL;
        }
        /* Copy into host heap and immediately release Rust allocation via Rust's own free */
        char *host_copy = (char *)malloc(resp_len + 1u);
        if (!host_copy) {
            bridge->fn_free(rust_resp, resp_len);
            set_err(err_buf, err_cap, "host malloc failed");
            return NULL;
        }
        memcpy(host_copy, rust_resp, resp_len);
        host_copy[resp_len] = '\0';
        bridge->fn_free(rust_resp, resp_len);
        if (out_len) *out_len = resp_len;
        return host_copy;
    }

    /* Pure-static CLI fallback mode (no dlopen): write request to temp file and invoke CLI */
    char tmp_req[] = "/tmp/gdp_bridge_req_XXXXXX";
    char tmp_res[] = "/tmp/gdp_bridge_res_XXXXXX";
    FILE *fr = fopen(tmp_req, "wb");
    if (!fr) {
        set_err(err_buf, err_cap, "CLI fallback failed to create temp request file");
        return NULL;
    }
    if (req_len > 0 && fwrite(req_json, 1u, req_len, fr) != req_len) {
        fclose(fr);
        remove(tmp_req);
        set_err(err_buf, err_cap, "CLI fallback failed to write request");
        return NULL;
    }
    fclose(fr);

    size_t cmd_cap = strlen(bridge->cli_path) + sizeof(tmp_req) + sizeof(tmp_res) + 32u;
    char *cmd = (char *)malloc(cmd_cap);
    if (!cmd) {
        remove(tmp_req);
        set_err(err_buf, err_cap, "out of memory");
        return NULL;
    }
    snprintf(cmd, cmd_cap, "\"%s\" < \"%s\" > \"%s\"", bridge->cli_path, tmp_req, tmp_res);
    int rc = system(cmd);
    free(cmd);
    remove(tmp_req);
    if (rc != 0) {
        remove(tmp_res);
        set_err(err_buf, err_cap, "CLI fallback command returned non-zero status");
        return NULL;
    }

    FILE *fo = fopen(tmp_res, "rb");
    if (!fo) {
        remove(tmp_res);
        set_err(err_buf, err_cap, "CLI fallback failed to read output");
        return NULL;
    }
    size_t cap = 4096u, len = 0;
    char *buf = (char *)malloc(cap);
    if (!buf) {
        fclose(fo);
        remove(tmp_res);
        set_err(err_buf, err_cap, "out of memory");
        return NULL;
    }
    for (;;) {
        if (len + 4096u + 1u > cap) {
            cap *= 2u;
            char *nb = (char *)realloc(buf, cap);
            if (!nb) {
                free(buf);
                fclose(fo);
                remove(tmp_res);
                set_err(err_buf, err_cap, "out of memory");
                return NULL;
            }
            buf = nb;
        }
        size_t n = fread(buf + len, 1u, 4096u, fo);
        len += n;
        if (n < 4096u) break;
    }
    fclose(fo);
    remove(tmp_res);
    buf[len] = '\0';
    if (out_len) *out_len = len;
    return buf;
}

/* Re-serialize an arbitrary parsed JSON value back to compact UTF-8 JSON for trusted kernel verification */
static void bridge_sb_put_str(char **buf, size_t *len, size_t *cap, const char *s, size_t n) {
    if (*len + n + 2u > *cap) {
        size_t nc = *cap ? *cap * 2u : 256u;
        while (nc < *len + n + 2u) nc *= 2u;
        char *nb = (char *)realloc(*buf, nc);
        if (!nb) return;
        *buf = nb;
        *cap = nc;
    }
    if (n > 0) memcpy(*buf + *len, s, n);
    *len += n;
    (*buf)[*len] = '\0';
}

static void bridge_serialize_json(const gdp_json_t *v, char **buf, size_t *len, size_t *cap) {
    if (!v) { bridge_sb_put_str(buf, len, cap, "null", 4); return; }
    switch (v->kind) {
        case GDP_JSON_NULL:
            bridge_sb_put_str(buf, len, cap, "null", 4);
            break;
        case GDP_JSON_BOOL:
            bridge_sb_put_str(buf, len, cap, v->u.b ? "true" : "false", v->u.b ? 4 : 5);
            break;
        case GDP_JSON_INT: {
            char tmp[32];
            int k = snprintf(tmp, sizeof(tmp), "%lld", (long long)v->u.i);
            if (k > 0) bridge_sb_put_str(buf, len, cap, tmp, (size_t)k);
            break;
        }
        case GDP_JSON_DOUBLE: {
            char tmp[64];
            int k = snprintf(tmp, sizeof(tmp), "%.17g", v->u.d);
            if (k > 0) bridge_sb_put_str(buf, len, cap, tmp, (size_t)k);
            break;
        }
        case GDP_JSON_STRING: {
            bridge_sb_put_str(buf, len, cap, "\"", 1);
            for (size_t i = 0; i < v->u.s.len; i++) {
                unsigned char ch = (unsigned char)v->u.s.ptr[i];
                if (ch == '"') bridge_sb_put_str(buf, len, cap, "\\\"", 2);
                else if (ch == '\\') bridge_sb_put_str(buf, len, cap, "\\\\", 2);
                else if (ch == '\n') bridge_sb_put_str(buf, len, cap, "\\n", 2);
                else if (ch == '\r') bridge_sb_put_str(buf, len, cap, "\\r", 2);
                else if (ch == '\t') bridge_sb_put_str(buf, len, cap, "\\t", 2);
                else if (ch < 0x20u) {
                    char esc[8];
                    int k = snprintf(esc, sizeof(esc), "\\u%04x", (unsigned)ch);
                    if (k > 0) bridge_sb_put_str(buf, len, cap, esc, (size_t)k);
                } else {
                    char c = (char)ch;
                    bridge_sb_put_str(buf, len, cap, &c, 1);
                }
            }
            bridge_sb_put_str(buf, len, cap, "\"", 1);
            break;
        }
        case GDP_JSON_ARRAY:
            bridge_sb_put_str(buf, len, cap, "[", 1);
            for (size_t i = 0; i < v->u.arr.len; i++) {
                if (i > 0) bridge_sb_put_str(buf, len, cap, ",", 1);
                bridge_serialize_json(v->u.arr.items[i], buf, len, cap);
            }
            bridge_sb_put_str(buf, len, cap, "]", 1);
            break;
        case GDP_JSON_OBJECT:
            bridge_sb_put_str(buf, len, cap, "{", 1);
            for (size_t i = 0; i < v->u.obj.len; i++) {
                if (i > 0) bridge_sb_put_str(buf, len, cap, ",", 1);
                gdp_json_t key_s;
                memset(&key_s, 0, sizeof(key_s));
                key_s.kind = GDP_JSON_STRING;
                key_s.u.s.ptr = v->u.obj.entries[i].key;
                key_s.u.s.len = v->u.obj.entries[i].key_len;
                bridge_serialize_json(&key_s, buf, len, cap);
                bridge_sb_put_str(buf, len, cap, ":", 1);
                bridge_serialize_json(v->u.obj.entries[i].val, buf, len, cap);
            }
            bridge_sb_put_str(buf, len, cap, "}", 1);
            break;
    }
}

bool gdp_bridge_prove_and_verify_rule(gdp_bridge_t *bridge, const gdp_rule_builder_t *rb,
                                      gdp_proof_t *out_proof, char *err_buf, size_t err_cap) {
    if (out_proof) memset(out_proof, 0, sizeof(*out_proof));
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !rb || !out_proof) {
        set_err(err_buf, err_cap, "invalid arguments");
        return false;
    }

    size_t req_len = 0;
    char *req_json = gdp_rb_to_prove_laws_json(rb, &req_len);
    if (!req_json || req_len == 0) {
        set_err(err_buf, err_cap, "failed to serialize rule to prove_laws JSON");
        return false;
    }

    size_t resp_len = 0;
    char *resp_json = gdp_bridge_raw_call(bridge, req_json, req_len, &resp_len, err_buf, err_cap);
    if (!resp_json) return false;

    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);
    gdp_json_t *resp = NULL;
    char jerr[256];
    if (!gdp_json_parse(resp_json, resp_len, &arena, &resp, jerr, sizeof(jerr))) {
        free(resp_json);
        gdp_arena_destroy(&arena);
        set_err(err_buf, err_cap, jerr);
        return false;
    }
    free(resp_json);

    const gdp_json_t *ok_j = gdp_json_obj_get(resp, "ok");
    if (!ok_j || ok_j->kind != GDP_JSON_BOOL || !ok_j->u.b) {
        const gdp_json_t *ej = gdp_json_obj_get(resp, "error");
        set_err(err_buf, err_cap, (ej && ej->kind == GDP_JSON_STRING) ? ej->u.s.ptr : "bridge returned ok=false");
        gdp_arena_destroy(&arena);
        return false;
    }
    const gdp_json_t *res_j = gdp_json_obj_get(resp, "result");
    const gdp_json_t *cert_j = gdp_json_obj_get(res_j, "certificate");
    if (!cert_j || cert_j->kind != GDP_JSON_OBJECT) {
        set_err(err_buf, err_cap, "zero-transport-trust refusal: bridge response omitted verifiable certificate");
        gdp_arena_destroy(&arena);
        return false;
    }

    /* Extract certificate JSON and ALWAYS re-verify inside pure-C23 trusted kernel! */
    char *cert_buf = NULL;
    size_t cert_len = 0, cert_cap = 0;
    bridge_serialize_json(cert_j, &cert_buf, &cert_len, &cert_cap);
    gdp_arena_destroy(&arena);

    if (!cert_buf || cert_len == 0) {
        free(cert_buf);
        set_err(err_buf, err_cap, "failed to serialize certificate for local C23 kernel verification");
        return false;
    }

    bool verified = gdp_seal_interchange_proof(cert_buf, cert_len, out_proof);
    free(cert_buf);
    if (!verified) {
        set_err(err_buf, err_cap, "zero-transport-trust refusal: C23 kernel REJECTED certificate returned by bridge");
        return false;
    }
    return true;
}

bool gdp_bridge_verify_document(gdp_bridge_t *bridge, const char *doc_json, size_t doc_len,
                                gdp_proof_t *out_proof, char *err_buf, size_t err_cap) {
    (void)bridge; /* Pure C23 kernel always verifies directly without trusting bridge transport */
    if (out_proof) memset(out_proof, 0, sizeof(*out_proof));
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!doc_json || doc_len == 0 || !out_proof) {
        set_err(err_buf, err_cap, "invalid arguments");
        return false;
    }
    if (!gdp_seal_interchange_proof(doc_json, doc_len, out_proof)) {
        set_err(err_buf, err_cap, "C23 trusted kernel refused interchange document");
        return false;
    }
    return true;
}
