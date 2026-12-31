// gdp_plugin.cpp — FTLC Native Compiler Plugin for gdp-wired (FTLC 0.5.9+)
//
// Zero-solver-trust compile-time proof verification & verified rule emission:
//   1. .loaders    = {".gdp.json", ".gdpcert"}  (__load("budget.gdp.json"))
//      Kernel-verifies a gdp-wired Interchange v1.0/v1.1/v1.2 certificate INSIDE FTLC at
//      compile time using c/src/gdp_wired_kernel.c! Tampered/invalid certificates fail the
//      build with exact FTLC diagnostics; valid certificates bake a constexpr struct
//      { proven, checked, goal_count, kind, version, sha256 } with zero runtime cost.
//   2. .providers  = {".gdp"}                   (__import("budget.gdp"))
//      Kernel-verifies an Interchange laws/goals certificate bundle at compile time and
//      emits optimizer-visible strict C23 (when !in.cxx) or C++23/C++26 contracts
//      (when in.cxx) rule + policy shield code directly into the translation unit.
//   3. .attributes = {"verified", "shield"}     ([[gdp::verified]], [[gdp::shield]])
//      Whole-program .check validates annotated declarations and .emit writes
//      <out>.out/gdp_trust_report.json.
//
// Thread-safety: gdp_wired_kernel.c has zero mutable global state; all hooks are noexcept.

#include "plugin/load.h"
#include "plugin/plugin.h"
#include "gdp_wired.h"

#include <cstdio>
#include <cstring>

namespace Ftl::Plugins::Gdp {

using Ftl::Plugin::Attr;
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

// --- Doc tree helpers for __load ----------------------------------------------------------------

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

// --- Hook 1: .loaders = {".gdp.json", ".gdpcert"} (__load) --------------------------------------

static void load_cert(const FileIn& in, Doc& d) noexcept {
    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);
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

    // Kernel verified! Populate constexpr-compatible Doc object:
    //   { proven: true, checked: true, goal_count: N, kind: "...", version: "...", sha256: "..." }
    d.nodes.reserve(8);
    u32 root = static_cast<u32>(d.nodes.size());
    d.nodes.emplace_back();
    d.nodes[root].k = DK::Obj;
    d.nodes[root].pos = 0;
    d.nodes[root].len = static_cast<u32>(in.bytes.size());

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

    gdp_arena_destroy(&arena);
}

// --- Hook 2: .providers = {".gdp"} (__import) ---------------------------------------------------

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
    bool failed = false;

    bool has(const Vec<String>& v, StringView s) const {
        for (const String& x : v) if (x == s) return true;
        return false;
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

static void provide_gdp(const FileIn& in, Out& out) noexcept {
    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);

    // 1. ALWAYS verify certificate through the pure-C23 trusted kernel first!
    gdp_report_t rep{};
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

    gdp_json_t* doc = nullptr;
    char jerr[256];
    if (!gdp_json_parse(in.bytes.data(), in.bytes.size(), &arena, &doc, jerr, sizeof(jerr))) {
        in.error(0, String("gdp __import JSON parse error: ") + jerr);
        gdp_arena_destroy(&arena);
        return;
    }

    // Determine rule prefix from machine.name or file stem
    String raw_name;
    const gdp_json_t* mj = gdp_json_obj_get(doc, "machine");
    if (mj && mj->kind == GDP_JSON_OBJECT) {
        const gdp_json_t* nm = gdp_json_obj_get(mj, "name");
        if (nm && nm->kind == GDP_JSON_STRING) raw_name = String(nm->u.s.ptr, nm->u.s.len);
    }
    if (raw_name.empty()) {
        StringView p = in.path;
        usize sl = p.rfind('/');
        if (sl != StringView::npos) p = p.substr(sl + 1);
        usize dt = p.find('.');
        if (dt != StringView::npos) p = p.substr(0, dt);
        raw_name = String(p);
    }
    String pfx = sanitize_c_prefix(raw_name);
    String mpfx = upper_str(pfx);

    // Emit verified certificate metadata (strict C23 when !in.cxx; C++23/26 constexpr when in.cxx)
    String code;
    code += "/* Generated at compile time by FTLC gdp-wired plugin (verified by gdp_wired_kernel.c) */\n";
    if (in.cxx) {
        code += "struct " + pfx + "_verified_cert {\n";
        code += "  bool proven;\n  bool checked;\n  unsigned int goal_count;\n  const char* sha256;\n  const char* kind;\n};\n";
        code += "inline constexpr " + pfx + "_verified_cert " + pfx + "_CERT = { true, true, " +
                std::to_string(rep.n_claims) + "u, \"" + String(rep.sha256, 64) + "\", \"" +
                String(rep.kind ? rep.kind : "unknown") + "\" };\n";
    } else {
        code += "typedef struct " + pfx + "_verified_cert {\n";
        code += "  bool proven;\n  bool checked;\n  unsigned int goal_count;\n  const char* sha256;\n  const char* kind;\n} " +
                pfx + "_verified_cert_t;\n";
        code += "static const " + pfx + "_verified_cert_t " + pfx + "_CERT = { true, true, " +
                std::to_string(rep.n_claims) + "u, \"" + String(rep.sha256, 64) + "\", \"" +
                String(rep.kind ? rep.kind : "unknown") + "\" };\n";
    }

    bool emit_contracts = false;
    if (in.cxx) {
        if (in.path.ends_with(".gdp26")) emit_contracts = true;
        const gdp_json_t* meta = gdp_json_obj_get(doc, "meta");
        const gdp_json_t* cj = meta ? gdp_json_obj_get(meta, "contracts") : nullptr;
        if (cj && cj->kind == GDP_JSON_BOOL && cj->u.b) emit_contracts = true;
    }

    // If this is a verified `laws` certificate carrying a machine, emit compiled rule + PolicyShield code!
    if (mj && mj->kind == GDP_JSON_OBJECT && rep.kind && std::strcmp(rep.kind, "laws") == 0) {
        const gdp_json_t* pj = gdp_json_obj_get(mj, "params");
        const gdp_json_t* ij = gdp_json_obj_get(mj, "inputs");
        const gdp_json_t* sj = gdp_json_obj_get(mj, "state");
        const gdp_json_t* stj = gdp_json_obj_get(mj, "step");
        const gdp_json_t* lj = gdp_json_obj_get(doc, "laws");
        if (gdp_json_obj_get(mj, "maps") != nullptr) {
            in.error(0, "gdp __import: map-state machines require emit_c header generation (scalar machines supported inline)");
            gdp_arena_destroy(&arena);
            return;
        }

        EmitExprCtx ec{in, pfx, mpfx, "p", "in", "st", "fl", {}, {}, {}, {}, false};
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

        // init
        String init_stmts;
        ec.st_expr = "";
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
        code += "{\n  const bool _fail = false; (void)_fail;\n  if (!p || !out_st) return false;\n";
        code += "  " + pfx + "_state_t st = {0};\n" + init_stmts + init_assign;
        code += "  *out_st = st; return true;\n}\n";

        // step
        ec.in_expr = "in";
        ec.st_expr = "st";
        ec.fl_expr = "fl";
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
        code += "{\n  " + pfx + "_step_result_t _fail = {0};\n  if (!p || !st || !in) return _fail;\n";
        code += "  " + pfx + "_flags_t fl = {0};\n  " + pfx + "_state_t next = *st;\n";
        code += flag_code + state_code;
        code += "  " + pfx + "_step_result_t res = { next, fl, true }; return res;\n}\n";

        // PolicyShield struct & enforce helper (always proven because kernel verified at import time!)
        code += "typedef struct " + pfx + "_shield { " + pfx + "_params_t params; " + pfx +
                "_state_t state; uint64_t steps; bool ready; } " + pfx + "_shield_t;\n";
        code += "static inline bool " + pfx + "_shield_init(" + pfx + "_shield_t* sh, const " + pfx + "_params_t* p) {\n";
        code += "  if (!sh || !p) return false; sh->params = *p; sh->steps = 0; sh->ready = " + pfx + "_init(p, &sh->state);\n";
        code += "  return sh->ready;\n}\n";

        if (ec.failed) {
            gdp_arena_destroy(&arena);
            return;
        }
    }

    out.code(code, 0);
    gdp_arena_destroy(&arena);
}

// --- Hook 3: .attributes = {"verified", "shield"} (.check & .emit) ------------------------------

static bool is_valid_sha256_arg(StringView s) {
    if (s.starts_with("sha256:")) s.remove_prefix(7);
    if (s.size() != 64) return false;
    for (char c : s) {
        bool hex = (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F');
        if (!hex) return false;
    }
    return true;
}

static void check_program(const Program& p, Diags& out) noexcept {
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
            }
        }
    }
}

static void emit_trust_report(const Program& p, Files& files) noexcept {
    Vec<const Decl*> verified = p.marked("gdp", "verified");
    Vec<const Decl*> shielded = p.marked("gdp", "shield");
    if (verified.empty() && shielded.empty()) return;

    String j = "{\n  \"schema\": \"gdp-wired/ftlc-trust-report/v1\",\n  \"plugin\": \"gdp\",\n";
    j += "  \"verified_decls\": [";
    for (usize i = 0; i < verified.size(); ++i) {
        const Decl* d = verified[i];
        const Attr* a = d->attr("gdp", "verified");
        if (i > 0) j += ",";
        j += "\n    {\"name\": " + Ftl::Plugin::json_string(d->qualified) +
             ", \"file\": " + Ftl::Plugin::json_string(d->pos.file) +
             ", \"line\": " + std::to_string(d->pos.line);
        if (a && a->args.size() == 1 && a->args[0].kind == Value::Kind::String) {
            j += ", \"digest\": " + Ftl::Plugin::json_string(a->args[0].s);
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
    .loaders = {".gdp.json", ".gdpcert"},
    .load = Ftl::Plugins::Gdp::load_cert,
    .providers = {".gdp", ".gdp26"},
    .provide = Ftl::Plugins::Gdp::provide_gdp,
    .check = Ftl::Plugins::Gdp::check_program,
    .emit = Ftl::Plugins::Gdp::emit_trust_report,
    .attributes = {"verified", "shield"},
});
