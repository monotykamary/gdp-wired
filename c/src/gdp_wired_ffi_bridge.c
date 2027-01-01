/*
 * gdp_wired_ffi_bridge.c — Optional Zero-Transport-Trust FFI Bridge to libgdp_wired_ffi.{so,dylib}
 *                          with Collision-Safe Pure-Static CLI Fallback Mode & Full C23 Workflow SDK.
 *
 * Strictly obeys FTLC `-fdlopen` ABI & dual-heap rules:
 *   1. Uses ONLY the 3 scalar/pointer C-ABI symbols:
 *        - uint8_t *gdp_wired_alloc(size_t len)
 *        - void     gdp_wired_free(uint8_t *ptr, size_t len)
 *        - uint8_t *gdp_wired_call(const uint8_t *req, size_t req_len, size_t *out_len)
 *      Zero structs by value, zero callbacks.
 *   2. Strict heap separation: every buffer allocated by libgdp_wired_ffi is freed ONLY by
 *      libgdp_wired_ffi's own `gdp_wired_free`. Every caller-facing buffer is allocated on the
 *      host heap (malloc / arena).
 *   3. Zero-Solver-Trust & Zero-Transport-Trust: NEVER trusts `"proven": true` or `"accepted": true`
 *      from the FFI library or CLI. Every Interchange certificate (`laws`, `goals`, `dagGoals`,
 *      `qgoals`, and lowered `stepLaws`/`kInduction`/`liveness` goals) is ALWAYS re-verified
 *      locally inside pure-C23 `gdp_wired_kernel.c` (`gdp_seal_interchange_proof`) before marking
 *      any `gdp_proof_t` valid/sealed!
 *   4. Pure-static production builds: compile with `-DGDP_WIRED_NO_DLOPEN` (or on WASI) to strip
 *      `<dlfcn.h>` completely while keeping `gdp_bridge_open_cli` available via collision-safe
 *      `mkstemp()` + `fork()`/`execvp()` (zero `/bin/sh` shell invocation!).
 */

#if !defined(_POSIX_C_SOURCE) && (defined(__linux__) || defined(__APPLE__) || defined(__unix__))
#define _POSIX_C_SOURCE 200809L
#endif

#include "gdp_wired.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if !defined(__wasi__) && (defined(__linux__) || defined(__APPLE__) || defined(__unix__))
#define GDP_HAVE_POSIX_CLI 1
#include <errno.h>
#include <fcntl.h>
#include <sys/wait.h>
#include <unistd.h>
#else
#define GDP_HAVE_POSIX_CLI 0
#endif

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
    void *dl_handle;
    ffi_alloc_fn fn_alloc;
    ffi_free_fn fn_free;
    ffi_call_fn fn_call;
    char *cli_path;
    gdp_bridge_mode_t mode;
};

static void set_err(char *err_buf, size_t err_cap, const char *msg) {
    if (err_buf && err_cap > 0) {
        snprintf(err_buf, err_cap, "%s", msg ? msg : "unknown error");
    }
}

/* =========================================================================
 * Growable Heap String Builder & JSON / IR Encoders
 * ========================================================================= */

typedef struct bridge_sb {
    char *buf;
    size_t len;
    size_t cap;
    bool oom;
} bridge_sb_t;

static void bsb_init(bridge_sb_t *sb) {
    sb->buf = NULL;
    sb->len = 0;
    sb->cap = 0;
    sb->oom = false;
}

static void bsb_free(bridge_sb_t *sb) {
    free(sb->buf);
    sb->buf = NULL;
    sb->len = 0;
    sb->cap = 0;
    sb->oom = false;
}

static void bsb_putn(bridge_sb_t *sb, const char *s, size_t n) {
    if (sb->oom) return;
    if (sb->len + n + 2u > sb->cap) {
        size_t nc = sb->cap ? sb->cap * 2u : 256u;
        while (nc < sb->len + n + 2u) {
            if (nc > ((size_t)-1) / 2u) {
                sb->oom = true;
                return;
            }
            nc *= 2u;
        }
        char *nb = (char *)realloc(sb->buf, nc);
        if (!nb) {
            sb->oom = true;
            return;
        }
        sb->buf = nb;
        sb->cap = nc;
    }
    if (n > 0 && s) memcpy(sb->buf + sb->len, s, n);
    sb->len += n;
    sb->buf[sb->len] = '\0';
}

static void bsb_puts(bridge_sb_t *sb, const char *s) {
    if (!s) return;
    bsb_putn(sb, s, strlen(s));
}

static void bsb_putc(bridge_sb_t *sb, char c) {
    bsb_putn(sb, &c, 1u);
}

static void bsb_put_u64(bridge_sb_t *sb, uint64_t v) {
    char tmp[32];
    int k = snprintf(tmp, sizeof(tmp), "%llu", (unsigned long long)v);
    if (k > 0) bsb_putn(sb, tmp, (size_t)k);
}

static void bsb_put_i64(bridge_sb_t *sb, int64_t v) {
    char tmp[32];
    int k = snprintf(tmp, sizeof(tmp), "%lld", (long long)v);
    if (k > 0) bsb_putn(sb, tmp, (size_t)k);
}

static void bsb_put_json_str_n(bridge_sb_t *sb, const char *s, size_t n) {
    bsb_putc(sb, '"');
    if (s) {
        for (size_t i = 0; i < n; i++) {
            unsigned char ch = (unsigned char)s[i];
            if (ch == '"') bsb_putn(sb, "\\\"", 2u);
            else if (ch == '\\') bsb_putn(sb, "\\\\", 2u);
            else if (ch == '\n') bsb_putn(sb, "\\n", 2u);
            else if (ch == '\r') bsb_putn(sb, "\\r", 2u);
            else if (ch == '\t') bsb_putn(sb, "\\t", 2u);
            else if (ch < 0x20u) {
                char esc[8];
                int k = snprintf(esc, sizeof(esc), "\\u%04x", (unsigned)ch);
                if (k > 0) bsb_putn(sb, esc, (size_t)k);
            } else {
                char c = (char)ch;
                bsb_putn(sb, &c, 1u);
            }
        }
    }
    bsb_putc(sb, '"');
}

static void bsb_put_json_str(bridge_sb_t *sb, const char *s) {
    bsb_put_json_str_n(sb, s ? s : "", s ? strlen(s) : 0u);
}

static void bsb_put_json(bridge_sb_t *sb, const gdp_json_t *v) {
    if (!v) {
        bsb_putn(sb, "null", 4u);
        return;
    }
    switch (v->kind) {
        case GDP_JSON_NULL:
            bsb_putn(sb, "null", 4u);
            break;
        case GDP_JSON_BOOL:
            bsb_putn(sb, v->u.b ? "true" : "false", v->u.b ? 4u : 5u);
            break;
        case GDP_JSON_INT:
            bsb_put_i64(sb, v->u.i);
            break;
        case GDP_JSON_DOUBLE: {
            char tmp[64];
            int k = snprintf(tmp, sizeof(tmp), "%.17g", v->u.d);
            if (k > 0) bsb_putn(sb, tmp, (size_t)k);
            break;
        }
        case GDP_JSON_STRING:
            bsb_put_json_str_n(sb, v->u.s.ptr, v->u.s.len);
            break;
        case GDP_JSON_ARRAY:
            bsb_putc(sb, '[');
            for (size_t i = 0; i < v->u.arr.len; i++) {
                if (i > 0) bsb_putc(sb, ',');
                bsb_put_json(sb, v->u.arr.items[i]);
            }
            bsb_putc(sb, ']');
            break;
        case GDP_JSON_OBJECT:
            bsb_putc(sb, '{');
            for (size_t i = 0; i < v->u.obj.len; i++) {
                if (i > 0) bsb_putc(sb, ',');
                bsb_put_json_str_n(sb, v->u.obj.entries[i].key, v->u.obj.entries[i].key_len);
                bsb_putc(sb, ':');
                bsb_put_json(sb, v->u.obj.entries[i].val);
            }
            bsb_putc(sb, '}');
            break;
    }
}

static const char *json_to_arena_str(const gdp_json_t *v, gdp_arena_t *arena) {
    if (!v || v->kind == GDP_JSON_NULL || !arena) return NULL;
    bridge_sb_t sb;
    bsb_init(&sb);
    bsb_put_json(&sb, v);
    if (sb.oom || !sb.buf) {
        bsb_free(&sb);
        return NULL;
    }
    char *copy = gdp_arena_strndup(arena, sb.buf, sb.len);
    bsb_free(&sb);
    return copy;
}

static const char *json_str_to_arena(const gdp_json_t *v, gdp_arena_t *arena) {
    if (!v || v->kind != GDP_JSON_STRING || !arena) return NULL;
    return gdp_arena_strndup(arena, v->u.s.ptr, v->u.s.len);
}

static bool json_get_bool(const gdp_json_t *obj, const char *key, bool fallback) {
    const gdp_json_t *v = gdp_json_obj_get(obj, key);
    return (v && v->kind == GDP_JSON_BOOL) ? v->u.b : fallback;
}

static bool json_get_u64(const gdp_json_t *obj, const char *key, uint64_t *out) {
    const gdp_json_t *v = gdp_json_obj_get(obj, key);
    if (!v || v->kind != GDP_JSON_INT || v->u.i < 0) return false;
    if (out) *out = (uint64_t)v->u.i;
    return true;
}

static void bsb_put_c(bridge_sb_t *sb, const gdp_c_t *c);

static void bsb_put_e(bridge_sb_t *sb, const gdp_e_t *e) {
    if (!e) {
        bsb_puts(sb, "{\"op\":\"const\",\"value\":0}");
        return;
    }
    bsb_putc(sb, '{');
    switch (e->op) {
        case GDP_E_VAR:
            bsb_puts(sb, "\"op\":\"var\",\"name\":");
            bsb_put_json_str(sb, e->name);
            break;
        case GDP_E_CONST:
            bsb_puts(sb, "\"op\":\"const\",\"value\":");
            bsb_put_u64(sb, e->val);
            break;
        case GDP_E_ADD:
        case GDP_E_SUB:
        case GDP_E_MIN:
        case GDP_E_MAX:
        case GDP_E_PROD: {
            const char *op = (e->op == GDP_E_ADD) ? "add"
                           : (e->op == GDP_E_SUB) ? "sub"
                           : (e->op == GDP_E_MIN) ? "min"
                           : (e->op == GDP_E_MAX) ? "max" : "prod";
            bsb_puts(sb, "\"op\":\"");
            bsb_puts(sb, op);
            bsb_puts(sb, "\",\"a\":");
            bsb_put_e(sb, e->a);
            bsb_puts(sb, ",\"b\":");
            bsb_put_e(sb, e->b);
            break;
        }
        case GDP_E_MUL:
            bsb_puts(sb, "\"op\":\"mul\",\"k\":");
            bsb_put_u64(sb, e->val);
            bsb_puts(sb, ",\"a\":");
            bsb_put_e(sb, e->a);
            break;
        case GDP_E_IF:
            bsb_puts(sb, "\"op\":\"if\",\"c\":");
            bsb_put_c(sb, e->cond);
            bsb_puts(sb, ",\"then\":");
            bsb_put_e(sb, e->a);
            bsb_puts(sb, ",\"else\":");
            bsb_put_e(sb, e->b);
            break;
        case GDP_E_GET:
            bsb_puts(sb, "\"op\":\"get\",\"map\":");
            bsb_put_json_str(sb, e->name);
            bsb_puts(sb, ",\"key\":");
            bsb_put_e(sb, e->a);
            break;
        case GDP_E_TUP:
            bsb_puts(sb, "\"op\":\"tup\",\"a\":");
            bsb_put_e(sb, e->a);
            bsb_puts(sb, ",\"b\":");
            bsb_put_e(sb, e->b);
            break;
        case GDP_E_PROJ:
            bsb_puts(sb, "\"op\":\"proj\",\"k\":");
            bsb_put_u64(sb, e->val);
            bsb_puts(sb, ",\"a\":");
            bsb_put_e(sb, e->a);
            break;
    }
    bsb_putc(sb, '}');
}

static void bsb_put_c(bridge_sb_t *sb, const gdp_c_t *c) {
    if (!c) {
        bsb_puts(sb, "{\"op\":\"and\",\"xs\":[]}");
        return;
    }
    bsb_putc(sb, '{');
    switch (c->op) {
        case GDP_C_LT:
        case GDP_C_LE:
        case GDP_C_EQ: {
            const char *op = (c->op == GDP_C_LT) ? "<"
                           : (c->op == GDP_C_LE) ? "<=" : "=";
            bsb_puts(sb, "\"op\":\"");
            bsb_puts(sb, op);
            bsb_puts(sb, "\",\"a\":");
            bsb_put_e(sb, c->a);
            bsb_puts(sb, ",\"b\":");
            bsb_put_e(sb, c->b);
            break;
        }
        case GDP_C_AND:
        case GDP_C_OR:
            bsb_puts(sb, "\"op\":\"");
            bsb_puts(sb, c->op == GDP_C_AND ? "and" : "or");
            bsb_puts(sb, "\",\"xs\":[");
            for (size_t i = 0; i < c->n_xs; i++) {
                if (i > 0) bsb_putc(sb, ',');
                bsb_put_c(sb, c->xs[i]);
            }
            bsb_putc(sb, ']');
            break;
        case GDP_C_NOT:
            bsb_puts(sb, "\"op\":\"not\",\"x\":");
            bsb_put_c(sb, c->x);
            break;
        case GDP_C_FLAG:
            bsb_puts(sb, "\"op\":\"flag\",\"name\":");
            bsb_put_json_str(sb, c->name);
            break;
        case GDP_C_ALL:
            bsb_puts(sb, "\"op\":\"all\",\"key\":");
            bsb_put_json_str(sb, c->name);
            if (c->n_keys > 0) {
                bsb_puts(sb, ",\"keys\":[");
                for (size_t i = 0; i < c->n_keys; i++) {
                    if (i > 0) bsb_putc(sb, ',');
                    bsb_put_json_str(sb, c->keys[i]);
                }
                bsb_putc(sb, ']');
            }
            bsb_puts(sb, ",\"c\":");
            bsb_put_c(sb, c->x);
            if (c->witness) {
                bsb_puts(sb, ",\"witness\":");
                bsb_put_e(sb, c->witness);
            }
            break;
    }
    bsb_putc(sb, '}');
}

static void bsb_put_machine(bridge_sb_t *sb, const gdp_rule_builder_t *rb) {
    bsb_puts(sb, "{\"name\":");
    bsb_put_json_str(sb, (rb && rb->name) ? rb->name : "rule");
    bsb_puts(sb, ",\"params\":[");
    for (size_t i = 0; i < rb->n_params; i++) {
        if (i > 0) bsb_putc(sb, ',');
        bsb_put_json_str(sb, rb->params[i]);
    }
    bsb_puts(sb, "],\"inputs\":[");
    for (size_t i = 0; i < rb->n_inputs; i++) {
        if (i > 0) bsb_putc(sb, ',');
        bsb_put_json_str(sb, rb->inputs[i]);
    }
    bsb_puts(sb, "],\"state\":{");
    for (size_t i = 0; i < rb->n_init_state; i++) {
        if (i > 0) bsb_putc(sb, ',');
        bsb_put_json_str(sb, rb->init_state[i].name);
        bsb_putc(sb, ':');
        bsb_put_e(sb, rb->init_state[i].expr);
    }
    bsb_putc(sb, '}');
    if (rb->n_maps > 0) {
        bsb_puts(sb, ",\"maps\":{");
        for (size_t i = 0; i < rb->n_maps; i++) {
            if (i > 0) bsb_putc(sb, ',');
            bsb_put_json_str(sb, rb->maps[i].name);
            bsb_putc(sb, ':');
            bsb_put_u64(sb, rb->maps[i].default_val);
        }
        bsb_putc(sb, '}');
    }
    if (rb->n_input_maps > 0) {
        bsb_puts(sb, ",\"inputMaps\":[");
        for (size_t i = 0; i < rb->n_input_maps; i++) {
            if (i > 0) bsb_putc(sb, ',');
            bsb_put_json_str(sb, rb->input_maps[i]);
        }
        bsb_putc(sb, ']');
    }
    bsb_puts(sb, ",\"step\":{");
    bool step_sep = false;
    if (rb->n_flags > 0) {
        bsb_puts(sb, "\"flags\":{");
        for (size_t i = 0; i < rb->n_flags; i++) {
            if (i > 0) bsb_putc(sb, ',');
            bsb_put_json_str(sb, rb->flags[i].name);
            bsb_putc(sb, ':');
            bsb_put_c(sb, rb->flags[i].cond);
        }
        bsb_putc(sb, '}');
        step_sep = true;
    }
    if (rb->n_step_state > 0) {
        if (step_sep) bsb_putc(sb, ',');
        bsb_puts(sb, "\"state\":{");
        for (size_t i = 0; i < rb->n_step_state; i++) {
            if (i > 0) bsb_putc(sb, ',');
            bsb_put_json_str(sb, rb->step_state[i].name);
            bsb_putc(sb, ':');
            bsb_put_e(sb, rb->step_state[i].expr);
        }
        bsb_putc(sb, '}');
        step_sep = true;
    }
    if (rb->n_step_maps > 0) {
        if (step_sep) bsb_putc(sb, ',');
        bsb_puts(sb, "\"maps\":{");
        for (size_t i = 0; i < rb->n_step_maps; i++) {
            if (i > 0) bsb_putc(sb, ',');
            bsb_put_json_str(sb, rb->step_maps[i].map_name);
            bsb_putc(sb, ':');
            if (rb->step_maps[i].each_var) {
                bsb_puts(sb, "{\"each\":");
                bsb_put_json_str(sb, rb->step_maps[i].each_var);
                bsb_puts(sb, ",\"value\":");
                bsb_put_e(sb, rb->step_maps[i].value);
                bsb_putc(sb, '}');
            } else {
                bsb_puts(sb, "{\"key\":");
                bsb_put_e(sb, rb->step_maps[i].key);
                bsb_puts(sb, ",\"value\":");
                bsb_put_e(sb, rb->step_maps[i].value);
                bsb_putc(sb, '}');
            }
        }
        bsb_putc(sb, '}');
    }
    bsb_putc(sb, '}');
    if (rb->pre) {
        bsb_puts(sb, ",\"pre\":");
        bsb_put_c(sb, rb->pre);
    }
    if (rb->assume) {
        bsb_puts(sb, ",\"assume\":");
        bsb_put_c(sb, rb->assume);
    }
    if (rb->n_sums > 0) {
        bsb_puts(sb, ",\"sums\":{");
        for (size_t i = 0; i < rb->n_sums; i++) {
            if (i > 0) bsb_putc(sb, ',');
            bsb_put_json_str(sb, rb->sums[i].name);
            bsb_puts(sb, ":{\"key\":");
            bsb_put_json_str(sb, rb->sums[i].key_var);
            bsb_puts(sb, ",\"term\":");
            bsb_put_e(sb, rb->sums[i].term);
            if (rb->sums[i].reset) {
                bsb_puts(sb, ",\"reset\":");
                bsb_put_c(sb, rb->sums[i].reset);
            }
            bsb_putc(sb, '}');
        }
        bsb_putc(sb, '}');
    }
    if (rb->n_counts > 0) {
        bsb_puts(sb, ",\"counts\":{");
        for (size_t i = 0; i < rb->n_counts; i++) {
            if (i > 0) bsb_putc(sb, ',');
            bsb_put_json_str(sb, rb->counts[i].name);
            bsb_puts(sb, ":{\"j\":");
            bsb_put_json_str(sb, rb->counts[i].j_var);
            bsb_puts(sb, ",\"key\":");
            bsb_put_json_str(sb, rb->counts[i].key_var);
            bsb_puts(sb, ",\"below\":");
            bsb_put_e(sb, rb->counts[i].below);
            bsb_puts(sb, ",\"body\":");
            bsb_put_e(sb, rb->counts[i].body);
            if (rb->counts[i].lo_var) {
                bsb_puts(sb, ",\"lo\":");
                bsb_put_json_str(sb, rb->counts[i].lo_var);
            }
            if (rb->counts[i].has_base) {
                bsb_puts(sb, ",\"base\":");
                bsb_put_u64(sb, rb->counts[i].base_val);
            }
            bsb_putc(sb, '}');
        }
        bsb_putc(sb, '}');
    }
    if (rb->n_fns > 0) {
        bsb_puts(sb, ",\"fns\":{");
        for (size_t i = 0; i < rb->n_fns; i++) {
            if (i > 0) bsb_putc(sb, ',');
            bsb_put_json_str(sb, rb->fns[i].name);
            char js_buf[64];
            if (rb->fns[i].kind == GDP_FN_DIV) {
                snprintf(js_buf, sizeof(js_buf), "(x) => Math.floor(x / %llu)", (unsigned long long)rb->fns[i].arg);
                bsb_puts(sb, ":{\"js\":");
                bsb_put_json_str(sb, js_buf);
                bsb_puts(sb, ",\"arity\":1,\"direct\":{\"kind\":\"div\",\"divisor\":");
                bsb_put_u64(sb, rb->fns[i].arg);
                bsb_puts(sb, "}}");
            } else if (rb->fns[i].kind == GDP_FN_MOD) {
                snprintf(js_buf, sizeof(js_buf), "(x) => x %% %llu", (unsigned long long)rb->fns[i].arg);
                bsb_puts(sb, ":{\"js\":");
                bsb_put_json_str(sb, js_buf);
                bsb_puts(sb, ",\"arity\":1,\"direct\":{\"kind\":\"mod\",\"divisor\":");
                bsb_put_u64(sb, rb->fns[i].arg);
                bsb_puts(sb, "}}");
            } else {
                snprintf(js_buf, sizeof(js_buf), "() => %llu", (unsigned long long)rb->fns[i].arg);
                bsb_puts(sb, ":{\"js\":");
                bsb_put_json_str(sb, js_buf);
                bsb_puts(sb, ",\"arity\":1,\"direct\":{\"kind\":\"const\",\"value\":");
                bsb_put_u64(sb, rb->fns[i].arg);
                bsb_puts(sb, "}}");
            }
        }
        bsb_putc(sb, '}');
        /* Emit Euclidean division axioms in `facts` for each unique div/mod divisor */
        bool any_divmod = false;
        for (size_t i = 0; i < rb->n_fns; i++) {
            if (rb->fns[i].kind == GDP_FN_DIV || rb->fns[i].kind == GDP_FN_MOD) {
                any_divmod = true;
                break;
            }
        }
        if (any_divmod) {
            bsb_puts(sb, ",\"facts\":[");
            bool fsep = false;
            for (size_t i = 0; i < rb->n_fns; i++) {
                if (rb->fns[i].kind != GDP_FN_DIV) continue;
                uint64_t d = rb->fns[i].arg;
                bool dup = false;
                for (size_t j = 0; j < i; j++) {
                    if (rb->fns[j].kind == GDP_FN_DIV && rb->fns[j].arg == d) { dup = true; break; }
                }
                if (dup) continue;
                if (fsep) bsb_putc(sb, ',');
                char buf[512];
                snprintf(buf, sizeof(buf),
                    "{\"name\":\"mod$%llu: euclid\",\"forall\":\"x$m\",\"holds\":{"
                    "\"op\":\"=\",\"a\":{\"op\":\"var\",\"name\":\"x$m\"},"
                    "\"b\":{\"op\":\"add\",\"a\":{\"op\":\"mul\",\"k\":%llu,"
                    "\"a\":{\"op\":\"get\",\"map\":\"div$%llu\",\"key\":{\"op\":\"var\",\"name\":\"x$m\"}}},"
                    "\"b\":{\"op\":\"get\",\"map\":\"mod$%llu\",\"key\":{\"op\":\"var\",\"name\":\"x$m\"}}}}},"
                    "{\"name\":\"mod$%llu: bound\",\"forall\":\"x$m\",\"holds\":{"
                    "\"op\":\"<\",\"a\":{\"op\":\"get\",\"map\":\"mod$%llu\",\"key\":{\"op\":\"var\",\"name\":\"x$m\"}},"
                    "\"b\":{\"op\":\"const\",\"value\":%llu}}}",
                    (unsigned long long)d, (unsigned long long)d, (unsigned long long)d,
                    (unsigned long long)d, (unsigned long long)d, (unsigned long long)d,
                    (unsigned long long)d);
                bsb_puts(sb, buf);
                fsep = true;
            }
            bsb_putc(sb, ']');
        }
    }
    bsb_putc(sb, '}');
}

static void bsb_put_law(bridge_sb_t *sb, const gdp_rb_kv_c_t *law) {
    bsb_puts(sb, "{\"name\":");
    bsb_put_json_str(sb, law->name);
    bsb_puts(sb, ",\"holds\":");
    bsb_put_c(sb, law->cond);
    bsb_putc(sb, '}');
}

static void bsb_put_laws_array(bridge_sb_t *sb, const gdp_rule_builder_t *rb,
                               bool skip_one, size_t skip_idx) {
    bsb_putc(sb, '[');
    bool first = true;
    for (size_t i = 0; i < rb->n_laws; i++) {
        if (skip_one && i == skip_idx) continue;
        if (!first) bsb_putc(sb, ',');
        first = false;
        bsb_put_law(sb, &rb->laws[i]);
    }
    bsb_putc(sb, ']');
}

static void bsb_put_step_law(bridge_sb_t *sb, const gdp_rb_step_law_t *sl) {
    bsb_puts(sb, "{\"name\":");
    bsb_put_json_str(sb, sl->name);
    if (sl->when_cond) {
        bsb_puts(sb, ",\"when\":");
        bsb_put_c(sb, sl->when_cond);
    }
    bsb_puts(sb, ",\"then\":");
    bsb_put_c(sb, sl->then_cond);
    if (sl->steps > 1u) {
        bsb_puts(sb, ",\"steps\":");
        bsb_put_u64(sb, (uint64_t)sl->steps);
    }
    bsb_putc(sb, '}');
}

static void bsb_put_step_laws_array(bridge_sb_t *sb, const gdp_rule_builder_t *rb) {
    bsb_putc(sb, '[');
    for (size_t i = 0; i < rb->n_step_laws; i++) {
        if (i > 0) bsb_putc(sb, ',');
        bsb_put_step_law(sb, &rb->step_laws[i]);
    }
    bsb_putc(sb, ']');
}

static void bsb_put_kv_e_obj(bridge_sb_t *sb, const gdp_rb_kv_e_t *kvs, size_t n) {
    bsb_putc(sb, '{');
    for (size_t i = 0; i < n; i++) {
        if (i > 0) bsb_putc(sb, ',');
        bsb_put_json_str(sb, kvs[i].name);
        bsb_putc(sb, ':');
        bsb_put_e(sb, kvs[i].expr);
    }
    bsb_putc(sb, '}');
}

/* =========================================================================
 * Additive Rule Builder & AST Helpers (Step Laws, Primed Vars, JSON->C)
 * ========================================================================= */

bool gdp_rb_add_step_law_when(gdp_rule_builder_t *rb, const char *name,
                              const gdp_c_t *when_cond, const gdp_c_t *then_cond,
                              size_t steps) {
    if (!rb || !rb->arena || !name || !then_cond) return false;
    if (rb->n_step_laws == rb->cap_step_laws) {
        size_t nc = rb->cap_step_laws ? rb->cap_step_laws * 2u : 8u;
        gdp_rb_step_law_t *na = (gdp_rb_step_law_t *)gdp_arena_alloc(
            rb->arena, nc * sizeof(gdp_rb_step_law_t), sizeof(void *));
        if (!na) return false;
        if (rb->n_step_laws > 0) {
            memcpy(na, rb->step_laws, rb->n_step_laws * sizeof(gdp_rb_step_law_t));
        }
        rb->step_laws = na;
        rb->cap_step_laws = nc;
    }
    char *dup = gdp_arena_strdup(rb->arena, name);
    if (!dup) return false;
    rb->step_laws[rb->n_step_laws].name = dup;
    rb->step_laws[rb->n_step_laws].when_cond = when_cond;
    rb->step_laws[rb->n_step_laws].then_cond = then_cond;
    rb->step_laws[rb->n_step_laws].steps = (steps == 0u) ? 1u : steps;
    rb->n_step_laws++;
    return !rb->arena->oom;
}

bool gdp_rb_add_step_law(gdp_rule_builder_t *rb, const char *name, const gdp_c_t *then_cond) {
    return gdp_rb_add_step_law_when(rb, name, NULL, then_cond, 1u);
}

static const char *prime_name(gdp_arena_t *a, const char *name) {
    if (!a || !name) return NULL;
    size_t n = strlen(name);
    if (n > 0 && name[n - 1u] == '\'') {
        return gdp_arena_strndup(a, name, n);
    }
    char *buf = (char *)gdp_arena_alloc(a, n + 2u, 1u);
    if (!buf) return NULL;
    memcpy(buf, name, n);
    buf[n] = '\'';
    buf[n + 1u] = '\0';
    return buf;
}

const gdp_e_t *gdp_e_next(gdp_arena_t *a, const gdp_e_t *expr) {
    if (!a || !expr) return NULL;
    switch (expr->op) {
        case GDP_E_VAR: {
            const char *pn = prime_name(a, expr->name);
            return pn ? gdp_e_var(a, pn) : NULL;
        }
        case GDP_E_CONST:
            return expr;
        case GDP_E_GET: {
            const char *pm = prime_name(a, expr->name);
            return pm ? gdp_e_get(a, pm, expr->a) : NULL;
        }
        case GDP_E_ADD:
            return gdp_e_add(a, gdp_e_next(a, expr->a), gdp_e_next(a, expr->b));
        case GDP_E_SUB:
            return gdp_e_sub(a, gdp_e_next(a, expr->a), gdp_e_next(a, expr->b));
        case GDP_E_PROD:
            return gdp_e_prod(a, gdp_e_next(a, expr->a), gdp_e_next(a, expr->b));
        case GDP_E_MIN:
            return gdp_e_min(a, gdp_e_next(a, expr->a), gdp_e_next(a, expr->b));
        case GDP_E_MAX:
            return gdp_e_max(a, gdp_e_next(a, expr->a), gdp_e_next(a, expr->b));
        case GDP_E_MUL:
            return gdp_e_mul(a, expr->val, gdp_e_next(a, expr->a));
        case GDP_E_IF:
            return gdp_e_if(a, expr->cond, gdp_e_next(a, expr->a), gdp_e_next(a, expr->b));
        case GDP_E_TUP:
            return gdp_e_tup(a, gdp_e_next(a, expr->a), gdp_e_next(a, expr->b));
        case GDP_E_PROJ:
            return gdp_e_proj(a, (uint8_t)expr->val, gdp_e_next(a, expr->a));
    }
    return NULL;
}

const gdp_c_t *gdp_c_true(gdp_arena_t *a) {
    return gdp_c_and(a, NULL, 0u);
}

const gdp_c_t *gdp_c_false(gdp_arena_t *a) {
    return gdp_c_or(a, NULL, 0u);
}

static const gdp_c_t *bridge_dec_c_json(gdp_arena_t *a, const gdp_json_t *v,
                                        char *err_buf, size_t err_cap);

static const gdp_e_t *bridge_dec_e_json(gdp_arena_t *a, const gdp_json_t *v,
                                        char *err_buf, size_t err_cap) {
    if (!v || v->kind != GDP_JSON_OBJECT) {
        set_err(err_buf, err_cap, "expr JSON: expected object");
        return NULL;
    }
    const gdp_json_t *opj = gdp_json_obj_get(v, "op");
    if (!opj || opj->kind != GDP_JSON_STRING) {
        set_err(err_buf, err_cap, "expr JSON: missing op");
        return NULL;
    }
    const char *op = opj->u.s.ptr;
    if (strcmp(op, "var") == 0) {
        const gdp_json_t *nj = gdp_json_obj_get(v, "name");
        if (!nj || nj->kind != GDP_JSON_STRING) {
            set_err(err_buf, err_cap, "expr var: missing name");
            return NULL;
        }
        return gdp_e_var(a, nj->u.s.ptr);
    }
    if (strcmp(op, "const") == 0) {
        uint64_t val = 0;
        if (!json_get_u64(v, "value", &val)) {
            set_err(err_buf, err_cap, "expr const: invalid value");
            return NULL;
        }
        return gdp_e_const(a, val);
    }
    if (strcmp(op, "add") == 0 || strcmp(op, "sub") == 0 || strcmp(op, "min") == 0 ||
        strcmp(op, "max") == 0 || strcmp(op, "prod") == 0) {
        const gdp_e_t *ea = bridge_dec_e_json(a, gdp_json_obj_get(v, "a"), err_buf, err_cap);
        const gdp_e_t *eb = bridge_dec_e_json(a, gdp_json_obj_get(v, "b"), err_buf, err_cap);
        if (!ea || !eb) return NULL;
        if (strcmp(op, "add") == 0) return gdp_e_add(a, ea, eb);
        if (strcmp(op, "sub") == 0) return gdp_e_sub(a, ea, eb);
        if (strcmp(op, "min") == 0) return gdp_e_min(a, ea, eb);
        if (strcmp(op, "max") == 0) return gdp_e_max(a, ea, eb);
        return gdp_e_prod(a, ea, eb);
    }
    if (strcmp(op, "mul") == 0) {
        uint64_t k = 0;
        if (!json_get_u64(v, "k", &k)) {
            set_err(err_buf, err_cap, "expr mul: invalid k");
            return NULL;
        }
        const gdp_e_t *ea = bridge_dec_e_json(a, gdp_json_obj_get(v, "a"), err_buf, err_cap);
        return ea ? gdp_e_mul(a, k, ea) : NULL;
    }
    if (strcmp(op, "if") == 0) {
        const gdp_c_t *cc = bridge_dec_c_json(a, gdp_json_obj_get(v, "c"), err_buf, err_cap);
        const gdp_e_t *te = bridge_dec_e_json(a, gdp_json_obj_get(v, "then"), err_buf, err_cap);
        const gdp_e_t *ee = bridge_dec_e_json(a, gdp_json_obj_get(v, "else"), err_buf, err_cap);
        return (cc && te && ee) ? gdp_e_if(a, cc, te, ee) : NULL;
    }
    if (strcmp(op, "get") == 0) {
        const gdp_json_t *mj = gdp_json_obj_get(v, "map");
        if (!mj || mj->kind != GDP_JSON_STRING) {
            set_err(err_buf, err_cap, "expr get: missing map");
            return NULL;
        }
        const gdp_e_t *ke = bridge_dec_e_json(a, gdp_json_obj_get(v, "key"), err_buf, err_cap);
        return ke ? gdp_e_get(a, mj->u.s.ptr, ke) : NULL;
    }
    if (strcmp(op, "tup") == 0) {
        const gdp_e_t *ea = bridge_dec_e_json(a, gdp_json_obj_get(v, "a"), err_buf, err_cap);
        const gdp_e_t *eb = bridge_dec_e_json(a, gdp_json_obj_get(v, "b"), err_buf, err_cap);
        return (ea && eb) ? gdp_e_tup(a, ea, eb) : NULL;
    }
    if (strcmp(op, "proj") == 0) {
        uint64_t k = 0;
        if (!json_get_u64(v, "k", &k) || k > 1u) {
            set_err(err_buf, err_cap, "expr proj: invalid k");
            return NULL;
        }
        const gdp_e_t *ea = bridge_dec_e_json(a, gdp_json_obj_get(v, "a"), err_buf, err_cap);
        return ea ? gdp_e_proj(a, (uint8_t)k, ea) : NULL;
    }
    set_err(err_buf, err_cap, "expr JSON: unsupported op");
    return NULL;
}

static const gdp_c_t *bridge_dec_c_json(gdp_arena_t *a, const gdp_json_t *v,
                                        char *err_buf, size_t err_cap) {
    if (!v || v->kind != GDP_JSON_OBJECT) {
        set_err(err_buf, err_cap, "cond JSON: expected object");
        return NULL;
    }
    const gdp_json_t *opj = gdp_json_obj_get(v, "op");
    if (!opj || opj->kind != GDP_JSON_STRING) {
        set_err(err_buf, err_cap, "cond JSON: missing op");
        return NULL;
    }
    const char *op = opj->u.s.ptr;
    if (strcmp(op, "<") == 0 || strcmp(op, "<=") == 0 || strcmp(op, "=") == 0) {
        const gdp_e_t *ea = bridge_dec_e_json(a, gdp_json_obj_get(v, "a"), err_buf, err_cap);
        const gdp_e_t *eb = bridge_dec_e_json(a, gdp_json_obj_get(v, "b"), err_buf, err_cap);
        if (!ea || !eb) return NULL;
        if (strcmp(op, "<") == 0) return gdp_c_lt(a, ea, eb);
        if (strcmp(op, "<=") == 0) return gdp_c_le(a, ea, eb);
        return gdp_c_eq(a, ea, eb);
    }
    if (strcmp(op, "and") == 0 || strcmp(op, "or") == 0) {
        const gdp_json_t *xsj = gdp_json_obj_get(v, "xs");
        if (!xsj || xsj->kind != GDP_JSON_ARRAY) {
            set_err(err_buf, err_cap, "cond and/or: missing xs array");
            return NULL;
        }
        size_t n = xsj->u.arr.len;
        const gdp_c_t **arr = NULL;
        if (n > 0) {
            arr = (const gdp_c_t **)gdp_arena_alloc(a, n * sizeof(const gdp_c_t *), sizeof(void *));
            if (!arr) {
                set_err(err_buf, err_cap, "arena out of memory");
                return NULL;
            }
            for (size_t i = 0; i < n; i++) {
                arr[i] = bridge_dec_c_json(a, xsj->u.arr.items[i], err_buf, err_cap);
                if (!arr[i]) return NULL;
            }
        }
        return (strcmp(op, "and") == 0) ? gdp_c_and(a, arr, n) : gdp_c_or(a, arr, n);
    }
    if (strcmp(op, "not") == 0) {
        const gdp_c_t *x = bridge_dec_c_json(a, gdp_json_obj_get(v, "x"), err_buf, err_cap);
        return x ? gdp_c_not(a, x) : NULL;
    }
    if (strcmp(op, "flag") == 0) {
        const gdp_json_t *nj = gdp_json_obj_get(v, "name");
        if (!nj || nj->kind != GDP_JSON_STRING) {
            set_err(err_buf, err_cap, "cond flag: missing name");
            return NULL;
        }
        return gdp_c_flag(a, nj->u.s.ptr);
    }
    set_err(err_buf, err_cap, "cond JSON: unsupported op");
    return NULL;
}

const gdp_c_t *gdp_c_from_json(gdp_arena_t *a, const char *json, size_t len,
                               char *err_buf, size_t err_cap) {
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!a || !json || len == 0) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_c_from_json");
        return NULL;
    }
    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    gdp_json_t *doc = NULL;
    char jerr[256];
    if (!gdp_json_parse(json, len, &scratch, &doc, jerr, sizeof(jerr))) {
        gdp_arena_destroy(&scratch);
        set_err(err_buf, err_cap, jerr);
        return NULL;
    }
    const gdp_c_t *res = bridge_dec_c_json(a, doc, err_buf, err_cap);
    gdp_arena_destroy(&scratch);
    return res;
}

/* =========================================================================
 * Bridge Lifecycle & Transport (dlopen OR Collision-Safe POSIX fork/execvp)
 * ========================================================================= */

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
    gdp_bridge_t *b = (gdp_bridge_t *)calloc(1u, sizeof(gdp_bridge_t));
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
    /* Reject shell metacharacters & control bytes defensively even though we use execvp() */
    for (const char *p = cli_path; *p; p++) {
        unsigned char c = (unsigned char)*p;
        if (c < 0x20u || c == ';' || c == '|' || c == '&' || c == '$' ||
            c == '`' || c == '\'' || c == '"') {
            set_err(err_buf, err_cap, "cli_path contains forbidden control or shell metacharacter");
            return NULL;
        }
    }
    gdp_bridge_t *b = (gdp_bridge_t *)calloc(1u, sizeof(gdp_bridge_t));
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

#if GDP_HAVE_POSIX_CLI
static bool write_all_fd(int fd, const char *buf, size_t len) {
    size_t off = 0;
    while (off < len) {
        ssize_t n = write(fd, buf + off, len - off);
        if (n < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        off += (size_t)n;
    }
    return true;
}

static char *bridge_cli_call_posix(const char *cli_path, const char *req_json, size_t req_len,
                                   size_t *out_len, char *err_buf, size_t err_cap) {
    const char *tmpdir = getenv("TMPDIR");
    size_t tlen = (tmpdir && tmpdir[0]) ? strlen(tmpdir) : 0u;
    if (tlen == 0u || tlen > 256u) {
        tmpdir = "/tmp";
        tlen = 4u;
    }
    while (tlen > 1u && tmpdir[tlen - 1u] == '/') tlen--;

    char req_path[320];
    char res_path[320];
    int rn1 = snprintf(req_path, sizeof(req_path), "%.*s/gdp_bridge_req_XXXXXX", (int)tlen, tmpdir);
    int rn2 = snprintf(res_path, sizeof(res_path), "%.*s/gdp_bridge_res_XXXXXX", (int)tlen, tmpdir);
    if (rn1 <= 0 || (size_t)rn1 >= sizeof(req_path) || rn2 <= 0 || (size_t)rn2 >= sizeof(res_path)) {
        set_err(err_buf, err_cap, "CLI fallback temp path formatting failed");
        return NULL;
    }

    int req_fd = mkstemp(req_path);
    if (req_fd < 0) {
        set_err(err_buf, err_cap, "CLI fallback mkstemp(req) failed");
        return NULL;
    }
    int res_fd = mkstemp(res_path);
    if (res_fd < 0) {
        close(req_fd);
        unlink(req_path);
        set_err(err_buf, err_cap, "CLI fallback mkstemp(res) failed");
        return NULL;
    }

    char *out_buf = NULL;
    size_t out_n = 0;

    if (req_len > 0 && !write_all_fd(req_fd, req_json, req_len)) {
        set_err(err_buf, err_cap, "CLI fallback failed to write request");
        goto cleanup;
    }
    if (lseek(req_fd, 0, SEEK_SET) < 0) {
        set_err(err_buf, err_cap, "CLI fallback failed to rewind request file");
        goto cleanup;
    }

    pid_t pid = fork();
    if (pid < 0) {
        set_err(err_buf, err_cap, "CLI fallback fork() failed");
        goto cleanup;
    }
    if (pid == 0) {
        /* Child process: wire stdin/stdout directly to the mkstemp FDs and execvp (zero shell!) */
        if (dup2(req_fd, STDIN_FILENO) < 0 || dup2(res_fd, STDOUT_FILENO) < 0) {
            _exit(126);
        }
        close(req_fd);
        close(res_fd);
        /* Copy cli_path to mutable argv[0] to satisfy POSIX char *const argv[] without cast warning */
        size_t plen = strlen(cli_path);
        char *prog = (char *)malloc(plen + 1u);
        if (!prog) _exit(126);
        memcpy(prog, cli_path, plen + 1u);
        char *argv_exec[2];
        argv_exec[0] = prog;
        argv_exec[1] = NULL;
        execvp(prog, argv_exec);
        _exit(127);
    }

    close(req_fd);
    req_fd = -1;

    int status = 0;
    pid_t wp = -1;
    do {
        wp = waitpid(pid, &status, 0);
    } while (wp < 0 && errno == EINTR);

    if (wp < 0) {
        set_err(err_buf, err_cap, "CLI fallback waitpid() failed");
        goto cleanup;
    }
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        set_err(err_buf, err_cap, "CLI fallback command returned non-zero status");
        goto cleanup;
    }

    if (lseek(res_fd, 0, SEEK_SET) < 0) {
        set_err(err_buf, err_cap, "CLI fallback failed to rewind response file");
        goto cleanup;
    }

    size_t cap = 4096u;
    out_buf = (char *)malloc(cap);
    if (!out_buf) {
        set_err(err_buf, err_cap, "out of memory");
        goto cleanup;
    }
    for (;;) {
        if (out_n + 4096u + 1u > cap) {
            size_t ncap = cap * 2u;
            char *nb = (char *)realloc(out_buf, ncap);
            if (!nb) {
                free(out_buf);
                out_buf = NULL;
                set_err(err_buf, err_cap, "out of memory");
                goto cleanup;
            }
            out_buf = nb;
            cap = ncap;
        }
        ssize_t n = read(res_fd, out_buf + out_n, 4096u);
        if (n < 0) {
            if (errno == EINTR) continue;
            free(out_buf);
            out_buf = NULL;
            set_err(err_buf, err_cap, "CLI fallback read() failed");
            goto cleanup;
        }
        if (n == 0) break;
        out_n += (size_t)n;
    }
    out_buf[out_n] = '\0';
    if (out_len) *out_len = out_n;

cleanup:
    if (req_fd >= 0) close(req_fd);
    if (res_fd >= 0) close(res_fd);
    unlink(req_path);
    unlink(res_path);
    return out_buf;
}
#endif

char *gdp_bridge_raw_call(gdp_bridge_t *bridge, const char *req_json, size_t req_len,
                          size_t *out_len, char *err_buf, size_t err_cap) {
    if (out_len) *out_len = 0;
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || (!req_json && req_len > 0)) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_raw_call");
        return NULL;
    }

    if (bridge->mode == GDP_BRIDGE_MODE_DLOPEN) {
        /* Allocate request buffer on Rust heap and free it ONLY on Rust heap! */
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

#if GDP_HAVE_POSIX_CLI
    return bridge_cli_call_posix(bridge->cli_path, req_json, req_len, out_len, err_buf, err_cap);
#else
    set_err(err_buf, err_cap, "CLI fallback requires POSIX fork/execvp/mkstemp support");
    return NULL;
#endif
}

/* =========================================================================
 * Internal RPC Dispatch & Zero-Transport-Trust Certificate Re-Verification
 * ========================================================================= */

static bool bridge_rpc_call(gdp_bridge_t *bridge, const bridge_sb_t *req_sb,
                            gdp_arena_t *scratch, const gdp_json_t **out_result,
                            char *err_buf, size_t err_cap) {
    if (out_result) *out_result = NULL;
    if (!req_sb || req_sb->oom || !req_sb->buf || req_sb->len == 0) {
        set_err(err_buf, err_cap, "failed to serialize RPC request JSON");
        return false;
    }
    size_t resp_len = 0;
    char *resp_json = gdp_bridge_raw_call(bridge, req_sb->buf, req_sb->len, &resp_len, err_buf, err_cap);
    if (!resp_json) return false;

    gdp_json_t *resp = NULL;
    char jerr[256];
    if (!gdp_json_parse(resp_json, resp_len, scratch, &resp, jerr, sizeof(jerr))) {
        free(resp_json);
        set_err(err_buf, err_cap, jerr);
        return false;
    }
    free(resp_json);

    const gdp_json_t *ok_j = gdp_json_obj_get(resp, "ok");
    if (!ok_j || ok_j->kind != GDP_JSON_BOOL || !ok_j->u.b) {
        const gdp_json_t *ej = gdp_json_obj_get(resp, "error");
        set_err(err_buf, err_cap,
                (ej && ej->kind == GDP_JSON_STRING) ? ej->u.s.ptr : "bridge returned ok=false");
        return false;
    }
    if (out_result) *out_result = gdp_json_obj_get(resp, "result");
    return true;
}

static bool is_higher_interchange_kind(const char *kind) {
    if (!kind) return false;
    return strcmp(kind, "stepLaws") == 0 ||
           strcmp(kind, "kInduction") == 0 ||
           strcmp(kind, "liveness") == 0 ||
           strcmp(kind, "progress") == 0 ||
           strcmp(kind, "loop") == 0 ||
           strcmp(kind, "fold") == 0 ||
           strcmp(kind, "qmachine") == 0 ||
           strcmp(kind, "recur") == 0 ||
           strcmp(kind, "cyclic") == 0 ||
           strcmp(kind, "termination") == 0;
}

/* Verify that a `kind: "laws"` certificate actually matches the requested machine and covers all its laws. */
static bool check_laws_cert_matches_rule(const gdp_json_t *cert_j, const gdp_rule_builder_t *rb,
                                         char *err_buf, size_t err_cap) {
    if (!rb) return true;
    const gdp_json_t *mj = gdp_json_obj_get(cert_j, "machine");
    const gdp_json_t *mn = gdp_json_obj_get(mj, "name");
    if (rb->name && (!mn || mn->kind != GDP_JSON_STRING || strcmp(mn->u.s.ptr, rb->name) != 0)) {
        set_err(err_buf, err_cap, "zero-transport-trust refusal: certificate machine name does not match requested rule");
        return false;
    }
    const gdp_json_t *lj = gdp_json_obj_get(cert_j, "laws");
    if (!lj || lj->kind != GDP_JSON_ARRAY) {
        set_err(err_buf, err_cap, "zero-transport-trust refusal: certificate missing laws array");
        return false;
    }
    for (size_t i = 0; i < rb->n_laws; i++) {
        bool found = false;
        for (size_t j = 0; j < lj->u.arr.len; j++) {
            const gdp_json_t *ln = gdp_json_obj_get(lj->u.arr.items[j], "name");
            if (ln && ln->kind == GDP_JSON_STRING && strcmp(ln->u.s.ptr, rb->laws[i].name) == 0) {
                found = true;
                break;
            }
        }
        if (!found) {
            set_err(err_buf, err_cap, "zero-transport-trust refusal: certificate omits a requested law");
            return false;
        }
    }
    return true;
}

static bool laws_cert_needs_lowering(const gdp_json_t *cert_j) {
    const gdp_json_t *mj = gdp_json_obj_get(cert_j, "machine");
    if (!mj || mj->kind != GDP_JSON_OBJECT) return false;
    static const char *const ext_keys[] = {
        "fns", "sums", "counts", "history", "leasts", "relations", "facts"
    };
    for (size_t i = 0; i < sizeof(ext_keys) / sizeof(ext_keys[0]); i++) {
        const gdp_json_t *v = gdp_json_obj_get(mj, ext_keys[i]);
        if (v && v->kind != GDP_JSON_NULL) {
            if (v->kind == GDP_JSON_ARRAY && v->u.arr.len == 0u) continue;
            if (v->kind == GDP_JSON_OBJECT && v->u.obj.len == 0u) continue;
            return true;
        }
    }
    return false;
}

/*
 * Locally re-verifies ANY returned Interchange certificate inside pure-C23 `gdp_wired_kernel.c`
 * (`gdp_seal_interchange_proof`) before sealing `out_proof`.
 *
 * - For `goals`, `dagGoals`, `qgoals`, and plain `laws`: verified 100% directly in `gdp_wired_kernel.c`.
 * - For extended `laws` (with `fns`/`sums`/`counts`/etc.) and higher-level kinds (`stepLaws`,
 *   `kInduction`, `liveness`, `loop`, `fold`, etc.): lowered to `goals`/`qgoals` via `goals_of`,
 *   validated non-empty (and containing `expected_goal_substr` if given), and then locally
 *   re-verified inside `gdp_wired_kernel.c`!
 */
static bool bridge_verify_and_seal_cert(gdp_bridge_t *bridge,
                                        const gdp_json_t *cert_j,
                                        const gdp_rule_builder_t *match_rb,
                                        const char *expected_goal_substr,
                                        gdp_proof_t *out_proof,
                                        char *err_buf, size_t err_cap) {
    if (out_proof) memset(out_proof, 0, sizeof(*out_proof));
    if (!cert_j || cert_j->kind != GDP_JSON_OBJECT || !out_proof) {
        set_err(err_buf, err_cap, "zero-transport-trust refusal: bridge response omitted verifiable certificate");
        return false;
    }

    const gdp_json_t *kind_j = gdp_json_obj_get(cert_j, "kind");
    const char *kind = (kind_j && kind_j->kind == GDP_JSON_STRING) ? kind_j->u.s.ptr : NULL;
    if (!kind) {
        set_err(err_buf, err_cap, "zero-transport-trust refusal: certificate missing kind");
        return false;
    }

    if (strcmp(kind, "laws") == 0 && match_rb) {
        if (!check_laws_cert_matches_rule(cert_j, match_rb, err_buf, err_cap)) {
            return false;
        }
    }

    bridge_sb_t cert_sb;
    bsb_init(&cert_sb);
    bsb_put_json(&cert_sb, cert_j);
    if (cert_sb.oom || !cert_sb.buf || cert_sb.len == 0) {
        bsb_free(&cert_sb);
        set_err(err_buf, err_cap, "failed to serialize certificate for local C23 kernel verification");
        return false;
    }

    bool needs_lower = is_higher_interchange_kind(kind) ||
                       (strcmp(kind, "laws") == 0 && laws_cert_needs_lowering(cert_j));

    /* Fast path: direct pure-C23 kernel check (handles goals, dagGoals, qgoals, plain laws) */
    if (!needs_lower) {
        bool ok = gdp_seal_interchange_proof(cert_sb.buf, cert_sb.len, out_proof);
        bsb_free(&cert_sb);
        if (!ok) {
            memset(out_proof, 0, sizeof(*out_proof));
            set_err(err_buf, err_cap,
                    "zero-transport-trust refusal: C23 kernel REJECTED certificate returned by bridge");
            return false;
        }
        return true;
    }

    /* Higher-level kind (stepLaws, kInduction, liveness, etc.): lower via goals_of, then verify locally! */
    if (!bridge) {
        bsb_free(&cert_sb);
        set_err(err_buf, err_cap,
                "cannot lower higher-level certificate to goals without an active bridge");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"goals_of\",\"doc\":");
    bsb_putn(&req, cert_sb.buf, cert_sb.len);
    bsb_putc(&req, '}');
    bsb_free(&cert_sb);

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *gdoc = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &gdoc, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok || !gdoc || gdoc->kind != GDP_JSON_OBJECT) {
        gdp_arena_destroy(&scratch);
        if (rpc_ok) set_err(err_buf, err_cap, "zero-transport-trust refusal: goals_of returned invalid document");
        return false;
    }

    const gdp_json_t *gkind_j = gdp_json_obj_get(gdoc, "kind");
    const char *gkind = (gkind_j && gkind_j->kind == GDP_JSON_STRING) ? gkind_j->u.s.ptr : NULL;
    const gdp_json_t *goals_arr = gdp_json_obj_get(gdoc, "goals");
    if (!gkind || (strcmp(gkind, "goals") != 0 && strcmp(gkind, "qgoals") != 0) ||
        !goals_arr || goals_arr->kind != GDP_JSON_ARRAY || goals_arr->u.arr.len == 0u) {
        gdp_arena_destroy(&scratch);
        set_err(err_buf, err_cap,
                "zero-transport-trust refusal: lowered goals document is empty or invalid");
        return false;
    }

    if (expected_goal_substr && expected_goal_substr[0]) {
        bool matched = false;
        for (size_t i = 0; i < goals_arr->u.arr.len; i++) {
            const gdp_json_t *gn = gdp_json_obj_get(goals_arr->u.arr.items[i], "name");
            if (gn && gn->kind == GDP_JSON_STRING && strstr(gn->u.s.ptr, expected_goal_substr) != NULL) {
                matched = true;
                break;
            }
        }
        if (!matched) {
            gdp_arena_destroy(&scratch);
            set_err(err_buf, err_cap,
                    "zero-transport-trust refusal: lowered goals do not cover expected claim");
            return false;
        }
    }

    bridge_sb_t goals_sb;
    bsb_init(&goals_sb);
    bsb_put_json(&goals_sb, gdoc);
    gdp_arena_destroy(&scratch);

    if (goals_sb.oom || !goals_sb.buf || goals_sb.len == 0) {
        bsb_free(&goals_sb);
        set_err(err_buf, err_cap, "failed to serialize lowered goals for C23 kernel verification");
        return false;
    }

    bool ok = gdp_seal_interchange_proof(goals_sb.buf, goals_sb.len, out_proof);
    bsb_free(&goals_sb);
    if (!ok) {
        memset(out_proof, 0, sizeof(*out_proof));
        set_err(err_buf, err_cap,
                "zero-transport-trust refusal: C23 kernel REJECTED lowered goals certificate");
        return false;
    }
    return true;
}

/* Populate a `gdp_prove_result_t` from a `VerdictDto` JSON object, ALWAYS locally verifying certs! */
static bool populate_prove_result(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                  const gdp_json_t *res_j,
                                  const gdp_rule_builder_t *match_rb,
                                  const char *expected_goal_substr,
                                  gdp_prove_result_t *out_res,
                                  char *err_buf, size_t err_cap) {
    memset(out_res, 0, sizeof(*out_res));
    out_res->verdict = GDP_VERDICT_ERROR;
    if (!res_j || res_j->kind != GDP_JSON_OBJECT) {
        set_err(err_buf, err_cap, "bridge returned non-object verdict result");
        return false;
    }

    out_res->raw_json = json_to_arena_str(res_j, arena);
    out_res->failing_goal = json_str_to_arena(gdp_json_obj_get(res_j, "goal"), arena);
    out_res->why = json_str_to_arena(gdp_json_obj_get(res_j, "why"), arena);
    out_res->witness_json = json_to_arena_str(gdp_json_obj_get(res_j, "witness"), arena);

    const gdp_json_t *inf_j = gdp_json_obj_get(res_j, "inferred_laws");
    if (inf_j && inf_j->kind == GDP_JSON_ARRAY) {
        out_res->n_inferred_laws = inf_j->u.arr.len;
    }

    bool proven = json_get_bool(res_j, "proven", false);
    bool checked = json_get_bool(res_j, "checked", false);

    if (proven && checked) {
        const gdp_json_t *cert_j = gdp_json_obj_get(res_j, "certificate");
        if (!bridge_verify_and_seal_cert(bridge, cert_j, match_rb, expected_goal_substr,
                                         &out_res->proof, err_buf, err_cap)) {
            out_res->verdict = GDP_VERDICT_ERROR;
            out_res->why = gdp_arena_strdup(arena, (err_buf && err_buf[0]) ? err_buf : "certificate verification failed");
            return false;
        }
        out_res->verdict = GDP_VERDICT_PROVEN;
        return true;
    }

    const gdp_json_t *stuck_j = gdp_json_obj_get(res_j, "stuck");
    const char *stuck = (stuck_j && stuck_j->kind == GDP_JSON_STRING) ? stuck_j->u.s.ptr : NULL;
    if (stuck && strcmp(stuck, "sat") == 0) {
        out_res->verdict = GDP_VERDICT_REFUTED;
    } else {
        out_res->verdict = GDP_VERDICT_UNKNOWN;
    }
    return true;
}

/* =========================================================================
 * Existing Core Bridge Entry Points (100% Backwards-Compatible)
 * ========================================================================= */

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
    bool ok = bridge_verify_and_seal_cert(bridge, cert_j, rb, NULL, out_proof, err_buf, err_cap);
    gdp_arena_destroy(&arena);
    return ok;
}

bool gdp_bridge_verify_document(gdp_bridge_t *bridge, const char *doc_json, size_t doc_len,
                                gdp_proof_t *out_proof, char *err_buf, size_t err_cap) {
    if (out_proof) memset(out_proof, 0, sizeof(*out_proof));
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!doc_json || doc_len == 0 || !out_proof) {
        set_err(err_buf, err_cap, "invalid arguments");
        return false;
    }

    /* Direct pure-C23 verification first (handles goals, dagGoals, qgoals, laws with zero bridge calls) */
    if (gdp_seal_interchange_proof(doc_json, doc_len, out_proof)) {
        return true;
    }

    /* Only attempt goals_of lowering when a bridge is supplied AND kind is a higher-level format */
    if (bridge) {
        gdp_arena_t scratch;
        gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
        gdp_json_t *doc = NULL;
        char jerr[256];
        if (gdp_json_parse(doc_json, doc_len, &scratch, &doc, jerr, sizeof(jerr))) {
            const gdp_json_t *kj = gdp_json_obj_get(doc, "kind");
            if (kj && kj->kind == GDP_JSON_STRING && is_higher_interchange_kind(kj->u.s.ptr)) {
                bool ok = bridge_verify_and_seal_cert(bridge, doc, NULL, NULL, out_proof, err_buf, err_cap);
                gdp_arena_destroy(&scratch);
                return ok;
            }
        }
        gdp_arena_destroy(&scratch);
    }

    memset(out_proof, 0, sizeof(*out_proof));
    set_err(err_buf, err_cap, "C23 trusted kernel refused interchange document");
    return false;
}

/* =========================================================================
 * 2. Multi-Rule Conflict & Mutual-Violation Detection
 * ========================================================================= */

bool gdp_bridge_check_conflicts(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                const gdp_rule_entry_t *entries, size_t n_entries,
                                const char *const *compare_flags, size_t n_compare_flags,
                                gdp_conflict_report_t *out_report,
                                char *err_buf, size_t err_cap) {
    if (out_report) memset(out_report, 0, sizeof(*out_report));
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !out_report || (!entries && n_entries > 0)) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_check_conflicts");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"check_conflicts\",\"entries\":[");
    for (size_t i = 0; i < n_entries; i++) {
        const gdp_rule_entry_t *e = &entries[i];
        if (!e->rule) {
            bsb_free(&req);
            set_err(err_buf, err_cap, "check_conflicts entry has NULL rule");
            return false;
        }
        if (i > 0) bsb_putc(&req, ',');
        bsb_puts(&req, "{\"name\":");
        bsb_put_json_str(&req, (e->name && e->name[0]) ? e->name : e->rule->name);
        bsb_puts(&req, ",\"machine\":");
        bsb_put_machine(&req, e->rule);
        bsb_puts(&req, ",\"laws\":");
        bsb_put_laws_array(&req, e->rule, false, 0u);
        bsb_puts(&req, ",\"step_laws\":");
        bsb_put_step_laws_array(&req, e->rule);
        bsb_puts(&req, ",\"bindings\":{");
        for (size_t b = 0; b < e->n_bindings; b++) {
            if (b > 0) bsb_putc(&req, ',');
            bsb_put_json_str(&req, e->bindings[b].local_var);
            bsb_putc(&req, ':');
            bsb_put_json_str(&req, e->bindings[b].shared_var);
        }
        bsb_puts(&req, "}}");
    }
    bsb_puts(&req, "],\"compare_flags\":[");
    for (size_t i = 0; i < n_compare_flags; i++) {
        if (i > 0) bsb_putc(&req, ',');
        bsb_put_json_str(&req, compare_flags[i]);
    }
    bsb_puts(&req, "]}");

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok || !res_j || res_j->kind != GDP_JSON_OBJECT) {
        gdp_arena_destroy(&scratch);
        if (rpc_ok) set_err(err_buf, err_cap, "check_conflicts returned non-object result");
        return false;
    }

    out_report->ok = true;
    out_report->conflict_free = json_get_bool(res_j, "conflict_free", false);
    out_report->proven_conflict_free = json_get_bool(res_j, "proven_conflict_free", false);
    out_report->checked = json_get_bool(res_j, "checked", false);
    out_report->raw_json = json_to_arena_str(res_j, arena);

    const gdp_json_t *sc = gdp_json_obj_get(res_j, "schema_conflicts");
    const gdp_json_t *satc = gdp_json_obj_get(res_j, "satisfiability_conflicts");
    const gdp_json_t *ic = gdp_json_obj_get(res_j, "interference_conflicts");
    const gdp_json_t *dc = gdp_json_obj_get(res_j, "decision_conflicts");
    const gdp_json_t *dtc = gdp_json_obj_get(res_j, "dead_transition_conflicts");

    size_t n_sc = (sc && sc->kind == GDP_JSON_ARRAY) ? sc->u.arr.len : 0u;
    size_t n_satc = (satc && satc->kind == GDP_JSON_ARRAY) ? satc->u.arr.len : 0u;
    size_t n_ic = (ic && ic->kind == GDP_JSON_ARRAY) ? ic->u.arr.len : 0u;
    size_t n_dc = (dc && dc->kind == GDP_JSON_ARRAY) ? dc->u.arr.len : 0u;
    size_t n_dtc = (dtc && dtc->kind == GDP_JSON_ARRAY) ? dtc->u.arr.len : 0u;
    size_t total = n_sc + n_satc + n_ic + n_dc + n_dtc;

    out_report->n_conflicts = total;
    if (total > 0) {
        gdp_conflict_item_t *items = (gdp_conflict_item_t *)gdp_arena_calloc(
            arena, total, sizeof(gdp_conflict_item_t));
        if (!items) {
            gdp_arena_destroy(&scratch);
            set_err(err_buf, err_cap, "arena out of memory");
            return false;
        }
        size_t idx = 0;

        /* 1. Schema conflicts */
        for (size_t i = 0; i < n_sc; i++) {
            const gdp_json_t *it = sc->u.arr.items[i];
            const gdp_json_t *kj = gdp_json_obj_get(it, "kind");
            const gdp_json_t *rs = gdp_json_obj_get(it, "rules");
            char kbuf[64];
            snprintf(kbuf, sizeof(kbuf), "schema:%s",
                     (kj && kj->kind == GDP_JSON_STRING) ? kj->u.s.ptr : "unknown");
            items[idx].kind = gdp_arena_strdup(arena, kbuf);
            if (rs && rs->kind == GDP_JSON_ARRAY) {
                if (rs->u.arr.len >= 1u) items[idx].rule_a = json_str_to_arena(rs->u.arr.items[0], arena);
                if (rs->u.arr.len >= 2u) items[idx].rule_b = json_str_to_arena(rs->u.arr.items[1], arena);
            }
            items[idx].summary = json_str_to_arena(gdp_json_obj_get(it, "detail"), arena);
            items[idx].witness_json = NULL;
            idx++;
        }

        /* 2. Satisfiability conflicts */
        for (size_t i = 0; i < n_satc; i++) {
            const gdp_json_t *it = satc->u.arr.items[i];
            const gdp_json_t *kj = gdp_json_obj_get(it, "kind");
            const gdp_json_t *rs = gdp_json_obj_get(it, "rules");
            char kbuf[64];
            snprintf(kbuf, sizeof(kbuf), "satisfiability:%s",
                     (kj && kj->kind == GDP_JSON_STRING) ? kj->u.s.ptr : "unknown");
            items[idx].kind = gdp_arena_strdup(arena, kbuf);
            if (rs && rs->kind == GDP_JSON_ARRAY) {
                if (rs->u.arr.len >= 1u) items[idx].rule_a = json_str_to_arena(rs->u.arr.items[0], arena);
                if (rs->u.arr.len >= 2u) items[idx].rule_b = json_str_to_arena(rs->u.arr.items[1], arena);
            }
            items[idx].summary = json_str_to_arena(gdp_json_obj_get(it, "detail"), arena);
            items[idx].witness_json = NULL;
            idx++;
        }

        /* 3. Owicki-Gries cross-rule step interference conflicts */
        for (size_t i = 0; i < n_ic; i++) {
            const gdp_json_t *it = ic->u.arr.items[i];
            items[idx].kind = gdp_arena_strdup(arena, "interference");
            items[idx].rule_a = json_str_to_arena(gdp_json_obj_get(it, "writer"), arena);
            items[idx].rule_b = json_str_to_arena(gdp_json_obj_get(it, "target"), arena);
            items[idx].summary = json_str_to_arena(gdp_json_obj_get(it, "detail"), arena);
            items[idx].witness_json = json_to_arena_str(gdp_json_obj_get(it, "witness"), arena);
            idx++;
        }

        /* 4. Decision disagreement conflicts */
        for (size_t i = 0; i < n_dc; i++) {
            const gdp_json_t *it = dc->u.arr.items[i];
            const gdp_json_t *fl = gdp_json_obj_get(it, "flag");
            const gdp_json_t *rs = gdp_json_obj_get(it, "rules");
            const gdp_json_t *df = gdp_json_obj_get(it, "diff");
            const gdp_json_t *cl = gdp_json_obj_get(df, "classification");
            items[idx].kind = gdp_arena_strdup(arena, "decision");
            if (rs && rs->kind == GDP_JSON_ARRAY) {
                if (rs->u.arr.len >= 1u) items[idx].rule_a = json_str_to_arena(rs->u.arr.items[0], arena);
                if (rs->u.arr.len >= 2u) items[idx].rule_b = json_str_to_arena(rs->u.arr.items[1], arena);
            }
            char sbuf[256];
            snprintf(sbuf, sizeof(sbuf), "decision disagreement on flag '%s': %s",
                     (fl && fl->kind == GDP_JSON_STRING) ? fl->u.s.ptr : "?",
                     (cl && cl->kind == GDP_JSON_STRING) ? cl->u.s.ptr : "differs");
            items[idx].summary = gdp_arena_strdup(arena, sbuf);
            const gdp_json_t *na = gdp_json_obj_get(df, "newly_allowed");
            const gdp_json_t *nd = gdp_json_obj_get(df, "newly_denied");
            const gdp_json_t *wj = gdp_json_obj_get(na, "witness");
            if (!wj || wj->kind == GDP_JSON_NULL) wj = gdp_json_obj_get(nd, "witness");
            items[idx].witness_json = json_to_arena_str(wj, arena);
            idx++;
        }

        /* 5. Cross-rule dead transition conflicts */
        for (size_t i = 0; i < n_dtc; i++) {
            const gdp_json_t *it = dtc->u.arr.items[i];
            const gdp_json_t *fl = gdp_json_obj_get(it, "flag");
            const gdp_json_t *dr = gdp_json_obj_get(it, "disabled_rule");
            const gdp_json_t *db = gdp_json_obj_get(it, "disabled_by");
            items[idx].kind = gdp_arena_strdup(arena, "dead_transition");
            items[idx].rule_a = json_str_to_arena(dr, arena);
            items[idx].rule_b = json_str_to_arena(db, arena);
            char sbuf[256];
            snprintf(sbuf, sizeof(sbuf), "flag '%s' in '%s' permanently disabled by '%s'",
                     (fl && fl->kind == GDP_JSON_STRING) ? fl->u.s.ptr : "?",
                     (dr && dr->kind == GDP_JSON_STRING) ? dr->u.s.ptr : "?",
                     (db && db->kind == GDP_JSON_STRING) ? db->u.s.ptr : "?");
            items[idx].summary = gdp_arena_strdup(arena, sbuf);
            items[idx].witness_json = NULL;
            idx++;
        }
        out_report->conflicts = items;
    }

    gdp_arena_destroy(&scratch);
    return true;
}

/* =========================================================================
 * 3. Detailed Proving, Counterexample Search & Invariant Inference
 * ========================================================================= */

bool gdp_bridge_search_counterexample(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                      const gdp_rule_builder_t *rb, size_t law_index,
                                      size_t max_steps, size_t max_runs, bool minimize,
                                      bool *out_found, const char **out_cex_json,
                                      char *err_buf, size_t err_cap) {
    if (out_found) *out_found = false;
    if (out_cex_json) *out_cex_json = NULL;
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !rb || law_index >= rb->n_laws) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_search_counterexample");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"search_counterexample\",\"machine\":");
    bsb_put_machine(&req, rb);
    bsb_puts(&req, ",\"law\":");
    bsb_put_law(&req, &rb->laws[law_index]);
    if (max_steps > 0) {
        bsb_puts(&req, ",\"max_steps\":");
        bsb_put_u64(&req, (uint64_t)max_steps);
    }
    if (max_runs > 0) {
        bsb_puts(&req, ",\"max_runs\":");
        bsb_put_u64(&req, (uint64_t)max_runs);
    }
    bsb_puts(&req, minimize ? ",\"minimize\":true}" : ",\"minimize\":false}");

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok) {
        gdp_arena_destroy(&scratch);
        return false;
    }

    if (res_j && res_j->kind == GDP_JSON_OBJECT) {
        if (out_found) *out_found = true;
        if (out_cex_json) *out_cex_json = json_to_arena_str(res_j, arena);
    } else {
        if (out_found) *out_found = false;
        if (out_cex_json) *out_cex_json = NULL;
    }
    gdp_arena_destroy(&scratch);
    return true;
}

static size_t find_failing_law_index(const gdp_rule_builder_t *rb, const char *failing_goal) {
    if (!rb || !failing_goal) return 0u;
    for (size_t i = 0; i < rb->n_laws; i++) {
        size_t n = strlen(rb->laws[i].name);
        if (strncmp(failing_goal, rb->laws[i].name, n) == 0 &&
            (failing_goal[n] == '\0' || failing_goal[n] == ' ' || failing_goal[n] == '@')) {
            return i;
        }
    }
    return 0u;
}

bool gdp_bridge_prove_rule_detailed(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                    const gdp_rule_builder_t *rb, bool allow_infer,
                                    uint64_t budget, gdp_prove_result_t *out_res,
                                    char *err_buf, size_t err_cap) {
    if (out_res) {
        memset(out_res, 0, sizeof(*out_res));
        out_res->verdict = GDP_VERDICT_ERROR;
    }
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !rb || !out_res) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_prove_rule_detailed");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"prove_laws\",\"machine\":");
    bsb_put_machine(&req, rb);
    bsb_puts(&req, ",\"laws\":");
    bsb_put_laws_array(&req, rb, false, 0u);
    if (allow_infer) bsb_puts(&req, ",\"infer\":true");
    if (budget > 0) {
        bsb_puts(&req, ",\"budget\":");
        bsb_put_u64(&req, budget);
    }
    bsb_putc(&req, '}');

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok) {
        gdp_arena_destroy(&scratch);
        out_res->why = gdp_arena_strdup(arena, (err_buf && err_buf[0]) ? err_buf : "RPC failed");
        return false;
    }

    bool ok = populate_prove_result(bridge, arena, res_j, rb, NULL, out_res, err_buf, err_cap);
    gdp_arena_destroy(&scratch);
    if (!ok) return false;

    /* When refuted (stuck=="sat"), automatically attach a minimized concrete counterexample trace! */
    if (out_res->verdict == GDP_VERDICT_REFUTED && rb->n_laws > 0) {
        size_t start_idx = find_failing_law_index(rb, out_res->failing_goal);
        char cex_err[256];
        for (size_t k = 0; k < rb->n_laws; k++) {
            size_t idx = (start_idx + k) % rb->n_laws;
            bool found = false;
            const char *cex_json = NULL;
            if (gdp_bridge_search_counterexample(bridge, arena, rb, idx, 8u, 200u, true,
                                                 &found, &cex_json, cex_err, sizeof(cex_err)) &&
                found && cex_json) {
                out_res->counterexample_json = cex_json;
                break;
            }
        }
    }
    return true;
}

bool gdp_bridge_infer_laws(gdp_bridge_t *bridge, gdp_arena_t *arena,
                           const gdp_rule_builder_t *rb, uint64_t budget,
                           gdp_prove_result_t *out_res,
                           const char ***out_inferred_texts, size_t *out_n_inferred,
                           char *err_buf, size_t err_cap) {
    if (out_res) {
        memset(out_res, 0, sizeof(*out_res));
        out_res->verdict = GDP_VERDICT_ERROR;
    }
    if (out_inferred_texts) *out_inferred_texts = NULL;
    if (out_n_inferred) *out_n_inferred = 0u;
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !rb || !out_res) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_infer_laws");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"infer_laws\",\"machine\":");
    bsb_put_machine(&req, rb);
    bsb_puts(&req, ",\"laws\":");
    bsb_put_laws_array(&req, rb, false, 0u);
    if (budget > 0) {
        bsb_puts(&req, ",\"budget\":");
        bsb_put_u64(&req, budget);
    }
    bsb_putc(&req, '}');

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok || !res_j || res_j->kind != GDP_JSON_OBJECT) {
        gdp_arena_destroy(&scratch);
        if (rpc_ok) set_err(err_buf, err_cap, "infer_laws returned non-object result");
        return false;
    }

    /* Extract inferred helper law human-readable texts */
    const gdp_json_t *det_j = gdp_json_obj_get(res_j, "detailed");
    const gdp_json_t *laws_j = gdp_json_obj_get(res_j, "laws");
    size_t n_inf = (det_j && det_j->kind == GDP_JSON_ARRAY) ? det_j->u.arr.len
                 : (laws_j && laws_j->kind == GDP_JSON_ARRAY) ? laws_j->u.arr.len : 0u;
    const char **texts = NULL;
    if (n_inf > 0 && out_inferred_texts) {
        texts = (const char **)gdp_arena_calloc(arena, n_inf, sizeof(const char *));
        if (!texts) {
            gdp_arena_destroy(&scratch);
            set_err(err_buf, err_cap, "arena out of memory");
            return false;
        }
        for (size_t i = 0; i < n_inf; i++) {
            if (det_j && det_j->kind == GDP_JSON_ARRAY && i < det_j->u.arr.len) {
                texts[i] = json_str_to_arena(gdp_json_obj_get(det_j->u.arr.items[i], "text"), arena);
            } else if (laws_j && laws_j->kind == GDP_JSON_ARRAY && i < laws_j->u.arr.len) {
                texts[i] = json_str_to_arena(gdp_json_obj_get(laws_j->u.arr.items[i], "name"), arena);
            }
        }
    }

    /* Verify verdict + certificate locally in C23 kernel! */
    const gdp_json_t *verdict_j = gdp_json_obj_get(res_j, "verdict");
    bool ok = populate_prove_result(bridge, arena, verdict_j, rb, NULL, out_res, err_buf, err_cap);
    out_res->n_inferred_laws = n_inf;
    out_res->raw_json = json_to_arena_str(res_j, arena);
    if (out_inferred_texts) *out_inferred_texts = texts;
    if (out_n_inferred) *out_n_inferred = n_inf;

    gdp_arena_destroy(&scratch);
    return ok;
}

/* =========================================================================
 * 4. Guard Synthesis & Rule Hygiene Auditing
 * ========================================================================= */

bool gdp_bridge_synthesize_guard(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                 const gdp_rule_builder_t *rb, const char *flag_name,
                                 const char *const *reads, size_t n_reads,
                                 bool check_weakest, uint64_t budget,
                                 gdp_synth_guard_result_t *out_res,
                                 char *err_buf, size_t err_cap) {
    if (out_res) memset(out_res, 0, sizeof(*out_res));
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !rb || !flag_name || !flag_name[0] || !out_res) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_synthesize_guard");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"synthesize_guard\",\"machine\":");
    bsb_put_machine(&req, rb);
    bsb_puts(&req, ",\"flag\":");
    bsb_put_json_str(&req, flag_name);
    bsb_puts(&req, ",\"laws\":");
    bsb_put_laws_array(&req, rb, false, 0u);
    bsb_puts(&req, ",\"reads\":[");
    for (size_t i = 0; i < n_reads; i++) {
        if (i > 0) bsb_putc(&req, ',');
        bsb_put_json_str(&req, reads[i]);
    }
    bsb_puts(&req, check_weakest ? "],\"check_weakest\":true" : "],\"check_weakest\":false");
    if (budget > 0) {
        bsb_puts(&req, ",\"budget\":");
        bsb_put_u64(&req, budget);
    }
    bsb_putc(&req, '}');

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok || !res_j || res_j->kind != GDP_JSON_OBJECT) {
        gdp_arena_destroy(&scratch);
        if (rpc_ok) set_err(err_buf, err_cap, "synthesize_guard returned non-object result");
        return false;
    }

    out_res->proven = json_get_bool(res_j, "proven", false);
    out_res->checked = json_get_bool(res_j, "checked", false);
    out_res->weakest = json_get_bool(res_j, "weakest", false);
    out_res->guard_source = json_str_to_arena(gdp_json_obj_get(res_j, "guard_source"), arena);
    out_res->guard_json = json_to_arena_str(gdp_json_obj_get(res_j, "guard"), arena);
    out_res->repaired_machine_json = json_to_arena_str(gdp_json_obj_get(res_j, "repaired"), arena);
    out_res->tight_witness_json = json_to_arena_str(gdp_json_obj_get(res_j, "tight_witness"), arena);
    out_res->why = json_str_to_arena(gdp_json_obj_get(res_j, "why"), arena);
    out_res->raw_json = json_to_arena_str(res_j, arena);

    gdp_arena_destroy(&scratch);
    return true;
}

static const char **extract_str_array(const gdp_json_t *arr_j, gdp_arena_t *arena, size_t *out_n) {
    *out_n = 0;
    if (!arr_j || arr_j->kind != GDP_JSON_ARRAY || arr_j->u.arr.len == 0) return NULL;
    size_t n = arr_j->u.arr.len;
    const char **out = (const char **)gdp_arena_calloc(arena, n, sizeof(const char *));
    if (!out) return NULL;
    for (size_t i = 0; i < n; i++) {
        out[i] = json_str_to_arena(arr_j->u.arr.items[i], arena);
    }
    *out_n = n;
    return out;
}

bool gdp_bridge_audit_rule(gdp_bridge_t *bridge, gdp_arena_t *arena,
                           const gdp_rule_builder_t *rb, uint64_t budget,
                           gdp_audit_report_t *out_report,
                           char *err_buf, size_t err_cap) {
    if (out_report) memset(out_report, 0, sizeof(*out_report));
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !rb || !out_report) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_audit_rule");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"audit_machine\",\"machine\":");
    bsb_put_machine(&req, rb);
    bsb_puts(&req, ",\"laws\":");
    bsb_put_laws_array(&req, rb, false, 0u);
    bsb_puts(&req, ",\"step_laws\":");
    bsb_put_step_laws_array(&req, rb);
    if (budget > 0) {
        bsb_puts(&req, ",\"budget\":");
        bsb_put_u64(&req, budget);
    }
    bsb_putc(&req, '}');

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok || !res_j || res_j->kind != GDP_JSON_OBJECT) {
        gdp_arena_destroy(&scratch);
        if (rpc_ok) set_err(err_buf, err_cap, "audit_machine returned non-object result");
        return false;
    }

    out_report->clean = json_get_bool(res_j, "clean", false);
    out_report->pre_unsatisfiable = json_get_bool(res_j, "pre_unsatisfiable", false);
    out_report->assume_unsatisfiable = json_get_bool(res_j, "assume_unsatisfiable", false);
    out_report->dead_flags = extract_str_array(gdp_json_obj_get(res_j, "dead_flags"),
                                               arena, &out_report->n_dead_flags);
    out_report->always_true_flags = extract_str_array(gdp_json_obj_get(res_j, "always_true_flags"),
                                                      arena, &out_report->n_always_true_flags);
    out_report->vacuous_step_laws = extract_str_array(gdp_json_obj_get(res_j, "vacuous_step_laws"),
                                                      arena, &out_report->n_vacuous_step_laws);

    const gdp_json_t *sh_j = gdp_json_obj_get(res_j, "shadowed_arms");
    if (sh_j && sh_j->kind == GDP_JSON_ARRAY && sh_j->u.arr.len > 0) {
        size_t n = sh_j->u.arr.len;
        gdp_shadowed_arm_t *arms = (gdp_shadowed_arm_t *)gdp_arena_calloc(
            arena, n, sizeof(gdp_shadowed_arm_t));
        if (arms) {
            for (size_t i = 0; i < n; i++) {
                const gdp_json_t *it = sh_j->u.arr.items[i];
                uint64_t dep = 0;
                arms[i].state_field = json_str_to_arena(gdp_json_obj_get(it, "state_field"), arena);
                arms[i].depth = json_get_u64(it, "depth", &dep) ? (size_t)dep : 0u;
                arms[i].proven_unreachable = json_get_bool(it, "proven_unreachable", false);
            }
            out_report->shadowed_arms = arms;
            out_report->n_shadowed_arms = n;
        }
    }

    char sbuf[256];
    if (out_report->clean) {
        snprintf(sbuf, sizeof(sbuf), "clean");
    } else {
        snprintf(sbuf, sizeof(sbuf),
                 "issues: pre_unsat=%d assume_unsat=%d dead_flags=%zu always_true=%zu vacuous_step_laws=%zu shadowed_arms=%zu",
                 out_report->pre_unsatisfiable ? 1 : 0,
                 out_report->assume_unsatisfiable ? 1 : 0,
                 out_report->n_dead_flags,
                 out_report->n_always_true_flags,
                 out_report->n_vacuous_step_laws,
                 out_report->n_shadowed_arms);
    }
    out_report->summary = gdp_arena_strdup(arena, sbuf);
    out_report->raw_json = json_to_arena_str(res_j, arena);

    gdp_arena_destroy(&scratch);
    return true;
}

/* =========================================================================
 * 5. Semantic Diff & Live-State Migration Proving
 * ========================================================================= */

static void parse_delta_check(const gdp_json_t *j, gdp_arena_t *arena, gdp_delta_check_t *out) {
    memset(out, 0, sizeof(*out));
    if (!j || j->kind != GDP_JSON_OBJECT) return;
    out->possible = json_get_bool(j, "possible", false);
    out->proven = json_get_bool(j, "proven", false);
    out->checked = json_get_bool(j, "checked", false);
    out->witness_json = json_to_arena_str(gdp_json_obj_get(j, "witness"), arena);
}

bool gdp_bridge_diff_rules(gdp_bridge_t *bridge, gdp_arena_t *arena,
                           const gdp_rule_builder_t *old_rb,
                           const gdp_rule_builder_t *new_rb,
                           const char *compare_flag_old,
                           const char *compare_flag_new,
                           const gdp_rb_kv_e_t *state_map, size_t n_state_map,
                           uint64_t budget,
                           gdp_diff_result_t *out_res,
                           char *err_buf, size_t err_cap) {
    if (out_res) {
        memset(out_res, 0, sizeof(*out_res));
        out_res->classification = GDP_DIFF_UNKNOWN;
    }
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !old_rb || !new_rb ||
        !compare_flag_old || !compare_flag_new || !out_res) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_diff_rules");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"diff_machines\",\"old_machine\":");
    bsb_put_machine(&req, old_rb);
    bsb_puts(&req, ",\"new_machine\":");
    bsb_put_machine(&req, new_rb);
    bsb_puts(&req, ",\"compare_flag_old\":");
    bsb_put_json_str(&req, compare_flag_old);
    bsb_puts(&req, ",\"compare_flag_new\":");
    bsb_put_json_str(&req, compare_flag_new);
    bsb_puts(&req, ",\"old_laws\":");
    bsb_put_laws_array(&req, old_rb, false, 0u);
    if (state_map && n_state_map > 0) {
        bsb_puts(&req, ",\"state_map\":");
        bsb_put_kv_e_obj(&req, state_map, n_state_map);
    }
    if (budget > 0) {
        bsb_puts(&req, ",\"budget\":");
        bsb_put_u64(&req, budget);
    }
    bsb_putc(&req, '}');

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok || !res_j || res_j->kind != GDP_JSON_OBJECT) {
        gdp_arena_destroy(&scratch);
        if (rpc_ok) set_err(err_buf, err_cap, "diff_machines returned non-object result");
        return false;
    }

    const gdp_json_t *cj = gdp_json_obj_get(res_j, "classification");
    const char *cs = (cj && cj->kind == GDP_JSON_STRING) ? cj->u.s.ptr : "Unknown";
    out_res->classification_str = gdp_arena_strdup(arena, cs);
    if (strcmp(cs, "Equivalent") == 0) out_res->classification = GDP_DIFF_EQUIVALENT;
    else if (strcmp(cs, "StrictlyTighter") == 0) out_res->classification = GDP_DIFF_STRICTLY_TIGHTER;
    else if (strcmp(cs, "StrictlyLooser") == 0) out_res->classification = GDP_DIFF_STRICTLY_LOOSER;
    else if (strcmp(cs, "Incomparable") == 0) out_res->classification = GDP_DIFF_INCOMPARABLE;
    else out_res->classification = GDP_DIFF_UNKNOWN;

    parse_delta_check(gdp_json_obj_get(res_j, "newly_allowed"), arena, &out_res->newly_allowed);
    parse_delta_check(gdp_json_obj_get(res_j, "newly_denied"), arena, &out_res->newly_denied);
    out_res->raw_json = json_to_arena_str(res_j, arena);

    gdp_arena_destroy(&scratch);
    return true;
}

bool gdp_bridge_prove_migration(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                const gdp_rule_builder_t *v1_rb,
                                const gdp_rule_builder_t *v2_rb,
                                const gdp_rb_kv_e_t *migrate_map, size_t n_migrate,
                                const gdp_c_t *preserves_cond,
                                uint64_t budget,
                                gdp_migration_result_t *out_res,
                                char *err_buf, size_t err_cap) {
    if (out_res) memset(out_res, 0, sizeof(*out_res));
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !v1_rb || !v2_rb || !out_res || (!migrate_map && n_migrate > 0)) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_prove_migration");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"prove_migration\",\"v1\":");
    bsb_put_machine(&req, v1_rb);
    bsb_puts(&req, ",\"v2\":");
    bsb_put_machine(&req, v2_rb);
    bsb_puts(&req, ",\"v1_laws\":");
    bsb_put_laws_array(&req, v1_rb, false, 0u);
    bsb_puts(&req, ",\"v2_laws\":");
    bsb_put_laws_array(&req, v2_rb, false, 0u);
    bsb_puts(&req, ",\"migrate\":");
    bsb_put_kv_e_obj(&req, migrate_map, n_migrate);
    if (preserves_cond) {
        bsb_puts(&req, ",\"preserves\":");
        bsb_put_c(&req, preserves_cond);
    }
    if (budget > 0) {
        bsb_puts(&req, ",\"budget\":");
        bsb_put_u64(&req, budget);
    }
    bsb_putc(&req, '}');

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok || !res_j || res_j->kind != GDP_JSON_OBJECT) {
        gdp_arena_destroy(&scratch);
        if (rpc_ok) set_err(err_buf, err_cap, "prove_migration returned non-object result");
        return false;
    }

    out_res->proven = json_get_bool(res_j, "proven", false);
    out_res->checked = json_get_bool(res_j, "checked", false);
    out_res->v1_ok = json_get_bool(res_j, "v1_ok", false);
    out_res->transfer_ok = json_get_bool(res_j, "transfer_ok", false);
    out_res->v2_from_any_ok = json_get_bool(res_j, "v2_from_any_ok", false);
    out_res->why = json_str_to_arena(gdp_json_obj_get(res_j, "why"), arena);
    out_res->witness_json = json_to_arena_str(gdp_json_obj_get(res_j, "witness"), arena);
    out_res->raw_json = json_to_arena_str(res_j, arena);

    gdp_arena_destroy(&scratch);
    return true;
}

/* =========================================================================
 * 6. Step Laws, k-Induction, Liveness, Bounds & 64-bit BV Safety
 * ========================================================================= */

bool gdp_bridge_prove_step_laws(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                const gdp_rule_builder_t *rb, uint64_t budget,
                                gdp_prove_result_t *out_res,
                                char *err_buf, size_t err_cap) {
    if (out_res) {
        memset(out_res, 0, sizeof(*out_res));
        out_res->verdict = GDP_VERDICT_ERROR;
    }
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !rb || !out_res || rb->n_step_laws == 0u) {
        set_err(err_buf, err_cap, "invalid arguments (or no step laws) for gdp_bridge_prove_step_laws");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"prove_step_laws\",\"machine\":");
    bsb_put_machine(&req, rb);
    bsb_puts(&req, ",\"laws\":");
    bsb_put_laws_array(&req, rb, false, 0u);
    bsb_puts(&req, ",\"step_laws\":");
    bsb_put_step_laws_array(&req, rb);
    if (budget > 0) {
        bsb_puts(&req, ",\"budget\":");
        bsb_put_u64(&req, budget);
    }
    bsb_putc(&req, '}');

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok) {
        gdp_arena_destroy(&scratch);
        return false;
    }

    bool ok = populate_prove_result(bridge, arena, res_j, NULL, rb->step_laws[0].name,
                                    out_res, err_buf, err_cap);
    gdp_arena_destroy(&scratch);
    return ok;
}

bool gdp_bridge_prove_k_induction(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                  const gdp_rule_builder_t *rb,
                                  size_t target_law_index, size_t max_k,
                                  size_t *out_used_k, uint64_t budget,
                                  gdp_prove_result_t *out_res,
                                  char *err_buf, size_t err_cap) {
    if (out_used_k) *out_used_k = 0u;
    if (out_res) {
        memset(out_res, 0, sizeof(*out_res));
        out_res->verdict = GDP_VERDICT_ERROR;
    }
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !rb || !out_res || target_law_index >= rb->n_laws) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_prove_k_induction");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"prove_k_induction\",\"machine\":");
    bsb_put_machine(&req, rb);
    bsb_puts(&req, ",\"laws\":");
    bsb_put_laws_array(&req, rb, true, target_law_index);
    bsb_puts(&req, ",\"target\":");
    bsb_put_law(&req, &rb->laws[target_law_index]);
    if (max_k > 0) {
        bsb_puts(&req, ",\"max_k\":");
        bsb_put_u64(&req, (uint64_t)max_k);
    }
    if (budget > 0) {
        bsb_puts(&req, ",\"budget\":");
        bsb_put_u64(&req, budget);
    }
    bsb_putc(&req, '}');

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok) {
        gdp_arena_destroy(&scratch);
        return false;
    }

    uint64_t uk = 0;
    if (out_used_k && json_get_u64(res_j, "k", &uk)) {
        *out_used_k = (size_t)uk;
    }
    bool ok = populate_prove_result(bridge, arena, res_j, NULL, rb->laws[target_law_index].name,
                                    out_res, err_buf, err_cap);
    gdp_arena_destroy(&scratch);
    return ok;
}

bool gdp_bridge_prove_liveness(gdp_bridge_t *bridge, gdp_arena_t *arena,
                               const gdp_rule_builder_t *rb,
                               const gdp_liveness_spec_t *live,
                               uint64_t budget,
                               gdp_prove_result_t *out_res,
                               char *err_buf, size_t err_cap) {
    if (out_res) {
        memset(out_res, 0, sizeof(*out_res));
        out_res->verdict = GDP_VERDICT_ERROR;
    }
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !rb || !live || !live->name || !live->from || !live->to ||
        !live->rank || live->n_rank == 0u || !out_res) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_prove_liveness");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"prove_liveness\",\"machine\":");
    bsb_put_machine(&req, rb);
    bsb_puts(&req, ",\"laws\":");
    bsb_put_laws_array(&req, rb, false, 0u);
    bsb_puts(&req, ",\"liveness\":{\"name\":");
    bsb_put_json_str(&req, live->name);
    bsb_puts(&req, ",\"from\":");
    bsb_put_c(&req, live->from);
    bsb_puts(&req, ",\"to\":");
    bsb_put_c(&req, live->to);
    bsb_puts(&req, ",\"rank\":");
    if (live->n_rank == 1u) {
        bsb_put_e(&req, live->rank[0]);
    } else {
        bsb_putc(&req, '[');
        for (size_t i = 0; i < live->n_rank; i++) {
            if (i > 0) bsb_putc(&req, ',');
            bsb_put_e(&req, live->rank[i]);
        }
        bsb_putc(&req, ']');
    }
    if (live->request && live->n_request > 0) {
        bsb_puts(&req, ",\"request\":");
        bsb_put_kv_e_obj(&req, live->request, live->n_request);
    }
    if (live->helpful && live->n_helpful > 0) {
        bsb_puts(&req, ",\"helpful\":[");
        for (size_t i = 0; i < live->n_helpful; i++) {
            if (i > 0) bsb_putc(&req, ',');
            bsb_putc(&req, '{');
            if (live->helpful[i].when_cond) {
                bsb_puts(&req, "\"when\":");
                bsb_put_c(&req, live->helpful[i].when_cond);
                bsb_putc(&req, ',');
            }
            bsb_puts(&req, "\"request\":");
            bsb_put_kv_e_obj(&req, live->helpful[i].request, live->helpful[i].n_request);
            bsb_putc(&req, '}');
        }
        bsb_putc(&req, ']');
    }
    if (live->fairness == GDP_FAIRNESS_WEAK) {
        bsb_puts(&req, ",\"fairness\":\"weak\"");
    } else if (live->fairness == GDP_FAIRNESS_STRONG) {
        bsb_puts(&req, ",\"fairness\":\"strong\"");
    }
    bsb_putc(&req, '}');
    if (budget > 0) {
        bsb_puts(&req, ",\"budget\":");
        bsb_put_u64(&req, budget);
    }
    bsb_putc(&req, '}');

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok) {
        gdp_arena_destroy(&scratch);
        return false;
    }

    bool ok = populate_prove_result(bridge, arena, res_j, NULL, live->name,
                                    out_res, err_buf, err_cap);
    gdp_arena_destroy(&scratch);
    return ok;
}

static void parse_extremal_bound(const gdp_json_t *j, gdp_arena_t *arena,
                                 gdp_extremal_bound_t *out) {
    memset(out, 0, sizeof(*out));
    if (!j || j->kind != GDP_JSON_OBJECT) return;
    out->present = true;
    out->text = json_str_to_arena(gdp_json_obj_get(j, "text"), arena);
    out->proven = json_get_bool(j, "proven", false);
    out->checked = json_get_bool(j, "checked", false);
    out->tight = json_get_bool(j, "tight", false);
    const gdp_json_t *cj = gdp_json_obj_get(j, "constant");
    out->constant = (cj && cj->kind == GDP_JSON_INT) ? cj->u.i : 0;
    out->tight_witness_json = json_to_arena_str(gdp_json_obj_get(j, "tight_witness"), arena);

    const gdp_json_t *cfs = gdp_json_obj_get(j, "coefs");
    if (cfs && cfs->kind == GDP_JSON_OBJECT && cfs->u.obj.len > 0) {
        size_t n = cfs->u.obj.len;
        gdp_bound_coef_t *arr = (gdp_bound_coef_t *)gdp_arena_calloc(
            arena, n, sizeof(gdp_bound_coef_t));
        if (arr) {
            for (size_t i = 0; i < n; i++) {
                arr[i].param = gdp_arena_strndup(arena, cfs->u.obj.entries[i].key,
                                                 cfs->u.obj.entries[i].key_len);
                const gdp_json_t *v = cfs->u.obj.entries[i].val;
                arr[i].coef = (v && v->kind == GDP_JSON_INT) ? v->u.i : 0;
            }
            out->coefs = arr;
            out->n_coefs = n;
        }
    }
}

bool gdp_bridge_bounds_of(gdp_bridge_t *bridge, gdp_arena_t *arena,
                          const gdp_rule_builder_t *rb,
                          const gdp_e_t *target,
                          const char *const *basis_params, size_t n_basis,
                          gdp_bound_dir_t dir, uint64_t budget,
                          gdp_bounds_report_t *out_rep,
                          char *err_buf, size_t err_cap) {
    if (out_rep) memset(out_rep, 0, sizeof(*out_rep));
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !rb || !target || !out_rep || (!basis_params && n_basis > 0)) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_bounds_of");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"bounds_of\",\"machine\":");
    bsb_put_machine(&req, rb);
    bsb_puts(&req, ",\"laws\":");
    bsb_put_laws_array(&req, rb, false, 0u);
    bsb_puts(&req, ",\"target\":");
    bsb_put_e(&req, target);
    bsb_puts(&req, ",\"basis_params\":[");
    for (size_t i = 0; i < n_basis; i++) {
        if (i > 0) bsb_putc(&req, ',');
        bsb_put_json_str(&req, basis_params[i]);
    }
    const char *dstr = (dir == GDP_BOUND_UPPER) ? "upper"
                     : (dir == GDP_BOUND_LOWER) ? "lower" : "both";
    bsb_puts(&req, "],\"direction\":\"");
    bsb_puts(&req, dstr);
    bsb_putc(&req, '"');
    if (budget > 0) {
        bsb_puts(&req, ",\"budget\":");
        bsb_put_u64(&req, budget);
    }
    bsb_putc(&req, '}');

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok || !res_j || res_j->kind != GDP_JSON_OBJECT) {
        gdp_arena_destroy(&scratch);
        if (rpc_ok) set_err(err_buf, err_cap, "bounds_of returned non-object result");
        return false;
    }

    parse_extremal_bound(gdp_json_obj_get(res_j, "upper"), arena, &out_rep->upper);
    parse_extremal_bound(gdp_json_obj_get(res_j, "lower"), arena, &out_rep->lower);
    out_rep->raw_json = json_to_arena_str(res_j, arena);

    gdp_arena_destroy(&scratch);
    return true;
}

/* Structural check that a BV RUP proof object has valid non-empty steps ending in empty clause Add([]) */
static bool validate_bv_rup_proof_structure(const gdp_json_t *proof_j) {
    if (!proof_j || proof_j->kind != GDP_JSON_OBJECT) return false;
    const gdp_json_t *steps = gdp_json_obj_get(proof_j, "steps");
    if (!steps || steps->kind != GDP_JSON_ARRAY || steps->u.arr.len == 0u) return false;
    const gdp_json_t *last = steps->u.arr.items[steps->u.arr.len - 1u];
    if (!last || last->kind != GDP_JSON_OBJECT) return false;
    const gdp_json_t *add = gdp_json_obj_get(last, "Add");
    return add && add->kind == GDP_JSON_ARRAY && add->u.arr.len == 0u;
}

/* Exact raw JSON slice helpers (preserves full 64-bit unsigned ints > INT64_MAX verbatim) */
static void raw_json_skip_ws(const char *s, size_t len, size_t *pos) {
    while (*pos < len) {
        char c = s[*pos];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') (*pos)++;
        else break;
    }
}

static bool raw_json_skip_str(const char *s, size_t len, size_t *pos) {
    if (*pos >= len || s[*pos] != '"') return false;
    (*pos)++;
    while (*pos < len) {
        char c = s[(*pos)++];
        if (c == '\\') {
            if (*pos >= len) return false;
            (*pos)++;
        } else if (c == '"') {
            return true;
        }
    }
    return false;
}

static bool raw_json_skip_val(const char *s, size_t len, size_t *pos, unsigned depth) {
    if (depth > GDP_MAX_JSON_DEPTH) return false;
    raw_json_skip_ws(s, len, pos);
    if (*pos >= len) return false;
    char c = s[*pos];
    if (c == '"') return raw_json_skip_str(s, len, pos);
    if (c == '{' || c == '[') {
        char close_c = (c == '{') ? '}' : ']';
        (*pos)++;
        raw_json_skip_ws(s, len, pos);
        if (*pos < len && s[*pos] == close_c) {
            (*pos)++;
            return true;
        }
        for (;;) {
            if (c == '{') {
                raw_json_skip_ws(s, len, pos);
                if (!raw_json_skip_str(s, len, pos)) return false;
                raw_json_skip_ws(s, len, pos);
                if (*pos >= len || s[*pos] != ':') return false;
                (*pos)++;
            }
            if (!raw_json_skip_val(s, len, pos, depth + 1u)) return false;
            raw_json_skip_ws(s, len, pos);
            if (*pos >= len) return false;
            if (s[*pos] == ',') { (*pos)++; continue; }
            if (s[*pos] == close_c) { (*pos)++; return true; }
            return false;
        }
    }
    while (*pos < len) {
        char ch = s[*pos];
        if (ch == ',' || ch == '}' || ch == ']' || ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r') break;
        (*pos)++;
    }
    return true;
}

static bool raw_json_obj_field(const char *s, size_t len, const char *key,
                               const char **out_ptr, size_t *out_len) {
    size_t pos = 0, klen = strlen(key);
    raw_json_skip_ws(s, len, &pos);
    if (pos >= len || s[pos] != '{') return false;
    pos++;
    for (;;) {
        raw_json_skip_ws(s, len, &pos);
        if (pos >= len || s[pos] == '}') return false;
        size_t ks = pos + 1u;
        if (!raw_json_skip_str(s, len, &pos)) return false;
        size_t ke = pos - 1u;
        raw_json_skip_ws(s, len, &pos);
        if (pos >= len || s[pos] != ':') return false;
        pos++;
        raw_json_skip_ws(s, len, &pos);
        size_t vs = pos;
        if (!raw_json_skip_val(s, len, &pos, 0u)) return false;
        size_t ve = pos;
        if (ke >= ks && (ke - ks) == klen && memcmp(s + ks, key, klen) == 0) {
            *out_ptr = s + vs;
            *out_len = ve - vs;
            return true;
        }
        raw_json_skip_ws(s, len, &pos);
        if (pos < len && s[pos] == ',') { pos++; continue; }
        return false;
    }
}

bool gdp_bridge_prove_bv(gdp_bridge_t *bridge, gdp_arena_t *arena,
                         const char *name, const char *bv_cond_json,
                         bool check_traps, uint64_t budget,
                         gdp_bv_result_t *out_res,
                         char *err_buf, size_t err_cap) {
    if (out_res) {
        memset(out_res, 0, sizeof(*out_res));
        out_res->verdict = GDP_VERDICT_ERROR;
    }
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !name || !name[0] || !bv_cond_json || !bv_cond_json[0] || !out_res) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_prove_bv");
        return false;
    }

    /* Strictly validate bv_cond_json syntax, then forward verbatim to preserve full 64-bit u64 literals */
    size_t cond_len = strlen(bv_cond_json);
    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    gdp_json_t *claim_doc = NULL;
    char jerr[256];
    if (!gdp_json_parse(bv_cond_json, cond_len, &scratch, &claim_doc, jerr, sizeof(jerr))) {
        gdp_arena_destroy(&scratch);
        set_err(err_buf, err_cap, jerr);
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"prove_bv\",\"name\":");
    bsb_put_json_str(&req, name);
    bsb_puts(&req, ",\"claim\":");
    bsb_putn(&req, bv_cond_json, cond_len);
    bsb_puts(&req, check_traps ? ",\"check_traps\":true" : ",\"check_traps\":false");
    if (budget > 0) {
        bsb_puts(&req, ",\"budget\":");
        bsb_put_u64(&req, budget);
    }
    bsb_putc(&req, '}');
    gdp_arena_reset(&scratch);

    if (req.oom || !req.buf || req.len == 0) {
        bsb_free(&req);
        gdp_arena_destroy(&scratch);
        set_err(err_buf, err_cap, "failed to serialize prove_bv request");
        return false;
    }
    size_t resp_len = 0;
    char *resp_raw = gdp_bridge_raw_call(bridge, req.buf, req.len, &resp_len, err_buf, err_cap);
    bsb_free(&req);
    if (!resp_raw) {
        gdp_arena_destroy(&scratch);
        return false;
    }

    gdp_json_t *resp = NULL;
    if (!gdp_json_parse(resp_raw, resp_len, &scratch, &resp, jerr, sizeof(jerr))) {
        free(resp_raw);
        gdp_arena_destroy(&scratch);
        set_err(err_buf, err_cap, jerr);
        return false;
    }
    const gdp_json_t *ok_j = gdp_json_obj_get(resp, "ok");
    if (!ok_j || ok_j->kind != GDP_JSON_BOOL || !ok_j->u.b) {
        const gdp_json_t *ej = gdp_json_obj_get(resp, "error");
        set_err(err_buf, err_cap,
                (ej && ej->kind == GDP_JSON_STRING) ? ej->u.s.ptr : "bridge returned ok=false");
        free(resp_raw);
        gdp_arena_destroy(&scratch);
        return false;
    }
    const gdp_json_t *res_j = gdp_json_obj_get(resp, "result");
    if (!res_j || res_j->kind != GDP_JSON_OBJECT) {
        free(resp_raw);
        gdp_arena_destroy(&scratch);
        set_err(err_buf, err_cap, "prove_bv returned non-object result");
        return false;
    }

    /* Extract exact raw result slice so 64-bit unsigned counterexamples never lose precision */
    const char *raw_res_ptr = NULL;
    size_t raw_res_len = 0;
    if (raw_json_obj_field(resp_raw, resp_len, "result", &raw_res_ptr, &raw_res_len)) {
        out_res->raw_json = gdp_arena_strndup(arena, raw_res_ptr, raw_res_len);
    } else {
        out_res->raw_json = json_to_arena_str(res_j, arena);
    }

    const gdp_json_t *prov = gdp_json_obj_get(res_j, "Proven");
    const gdp_json_t *cex = gdp_json_obj_get(res_j, "Counterexample");
    const gdp_json_t *unk = gdp_json_obj_get(res_j, "Unknown");

    if (prov && prov->kind == GDP_JSON_OBJECT) {
        uint64_t cls = 0, stp = 0;
        bool chk = json_get_bool(prov, "checked", false);
        bool rup_ok = validate_bv_rup_proof_structure(gdp_json_obj_get(prov, "proof"));
        out_res->clauses = json_get_u64(prov, "clauses", &cls) ? (size_t)cls : 0u;
        out_res->rup_steps = json_get_u64(prov, "rup_steps", &stp) ? (size_t)stp : 0u;
        if (chk && rup_ok) {
            out_res->verdict = GDP_VERDICT_PROVEN;
            out_res->proven = true;
            out_res->checked = true;
        } else {
            free(resp_raw);
            gdp_arena_destroy(&scratch);
            out_res->verdict = GDP_VERDICT_ERROR;
            set_err(err_buf, err_cap,
                    "zero-transport-trust refusal: prove_bv claimed Proven without valid RUP proof");
            return false;
        }
    } else if (cex && cex->kind == GDP_JSON_OBJECT) {
        out_res->verdict = GDP_VERDICT_REFUTED;
        out_res->trapped = json_get_bool(cex, "trapped", false);
        out_res->reason = json_str_to_arena(gdp_json_obj_get(cex, "reason"), arena);
        const char *cex_ptr = NULL, *inp_ptr = NULL;
        size_t cex_len = 0, inp_len = 0;
        if (raw_res_ptr &&
            raw_json_obj_field(raw_res_ptr, raw_res_len, "Counterexample", &cex_ptr, &cex_len) &&
            raw_json_obj_field(cex_ptr, cex_len, "inputs", &inp_ptr, &inp_len)) {
            out_res->counterexample_json = gdp_arena_strndup(arena, inp_ptr, inp_len);
        } else {
            out_res->counterexample_json = json_to_arena_str(gdp_json_obj_get(cex, "inputs"), arena);
        }
    } else if (unk && unk->kind == GDP_JSON_OBJECT) {
        out_res->verdict = GDP_VERDICT_UNKNOWN;
        out_res->reason = json_str_to_arena(gdp_json_obj_get(unk, "why"), arena);
    } else {
        free(resp_raw);
        gdp_arena_destroy(&scratch);
        out_res->verdict = GDP_VERDICT_ERROR;
        set_err(err_buf, err_cap, "prove_bv returned unrecognized verdict variant");
        return false;
    }

    free(resp_raw);
    gdp_arena_destroy(&scratch);
    return true;
}

/* =========================================================================
 * 7. Stateless Decision Proving, Loop/Fold Proving & Standalone emit_c
 * ========================================================================= */

bool gdp_bridge_prove_decision(gdp_bridge_t *bridge, gdp_arena_t *arena,
                               const gdp_fun_builder_t *fb, uint64_t budget,
                               gdp_prove_result_t *out_res,
                               char *err_buf, size_t err_cap) {
    if (out_res) {
        memset(out_res, 0, sizeof(*out_res));
        out_res->verdict = GDP_VERDICT_ERROR;
    }
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !fb || !out_res) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_prove_decision");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"prove_decision\",\"machine\":");
    bsb_put_machine(&req, &fb->rb);
    bsb_puts(&req, ",\"laws\":");
    bsb_put_laws_array(&req, &fb->rb, false, 0u);
    if (budget > 0) {
        bsb_puts(&req, ",\"budget\":");
        bsb_put_u64(&req, budget);
    }
    bsb_putc(&req, '}');

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok) {
        gdp_arena_destroy(&scratch);
        out_res->why = gdp_arena_strdup(arena, (err_buf && err_buf[0]) ? err_buf : "RPC failed");
        return false;
    }

    const char *expected_law = (fb->rb.n_laws > 0) ? fb->rb.laws[0].name : NULL;
    bool ok = populate_prove_result(bridge, arena, res_j, &fb->rb, expected_law,
                                    out_res, err_buf, err_cap);
    gdp_arena_destroy(&scratch);
    return ok;
}

bool gdp_bridge_prove_loop(gdp_bridge_t *bridge, gdp_arena_t *arena,
                           const gdp_loop_spec_t *loop_spec, uint64_t budget,
                           gdp_prove_result_t *out_res,
                           char *err_buf, size_t err_cap) {
    if (out_res) {
        memset(out_res, 0, sizeof(*out_res));
        out_res->verdict = GDP_VERDICT_ERROR;
    }
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !loop_spec || !loop_spec->name || !loop_spec->while_cond || !out_res) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_prove_loop");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"prove_loop\",\"loop_def\":{\"name\":");
    bsb_put_json_str(&req, loop_spec->name);
    bsb_puts(&req, ",\"params\":[");
    for (size_t i = 0; i < loop_spec->n_params; i++) {
        if (i > 0) bsb_putc(&req, ',');
        bsb_put_json_str(&req, loop_spec->params[i]);
    }
    bsb_puts(&req, "],\"inputs\":[");
    for (size_t i = 0; i < loop_spec->n_inputs; i++) {
        if (i > 0) bsb_putc(&req, ',');
        bsb_put_json_str(&req, loop_spec->inputs[i]);
    }
    bsb_puts(&req, "],\"state\":");
    bsb_put_kv_e_obj(&req, loop_spec->init_state, loop_spec->n_init_state);
    bsb_puts(&req, ",\"while\":");
    bsb_put_c(&req, loop_spec->while_cond);
    bsb_puts(&req, ",\"body\":");
    bsb_put_kv_e_obj(&req, loop_spec->body, loop_spec->n_body);
    if (loop_spec->pre) {
        bsb_puts(&req, ",\"pre\":");
        bsb_put_c(&req, loop_spec->pre);
    }
    if (loop_spec->assume) {
        bsb_puts(&req, ",\"assume\":");
        bsb_put_c(&req, loop_spec->assume);
    }
    bsb_puts(&req, "},\"laws\":[");
    for (size_t i = 0; i < loop_spec->n_laws; i++) {
        if (i > 0) bsb_putc(&req, ',');
        bsb_put_law(&req, &loop_spec->laws[i]);
    }
    bsb_putc(&req, ']');
    if (loop_spec->rank && loop_spec->n_rank > 0) {
        bsb_puts(&req, ",\"rank\":");
        if (loop_spec->n_rank == 1u) {
            bsb_put_e(&req, loop_spec->rank[0]);
        } else {
            bsb_putc(&req, '[');
            for (size_t i = 0; i < loop_spec->n_rank; i++) {
                if (i > 0) bsb_putc(&req, ',');
                bsb_put_e(&req, loop_spec->rank[i]);
            }
            bsb_putc(&req, ']');
        }
    }
    if (budget > 0) {
        bsb_puts(&req, ",\"budget\":");
        bsb_put_u64(&req, budget);
    }
    bsb_putc(&req, '}');

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok) {
        gdp_arena_destroy(&scratch);
        return false;
    }

    const char *expected = (loop_spec->n_laws > 0) ? loop_spec->laws[0].name : NULL;
    bool ok = populate_prove_result(bridge, arena, res_j, NULL, expected,
                                    out_res, err_buf, err_cap);
    gdp_arena_destroy(&scratch);
    return ok;
}

bool gdp_bridge_prove_fold(gdp_bridge_t *bridge, gdp_arena_t *arena,
                           const gdp_fold_spec_t *fold_spec, uint64_t budget,
                           gdp_prove_result_t *out_res,
                           char *err_buf, size_t err_cap) {
    if (out_res) {
        memset(out_res, 0, sizeof(*out_res));
        out_res->verdict = GDP_VERDICT_ERROR;
    }
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !fold_spec || !fold_spec->name || !out_res) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_prove_fold");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"prove_fold\",\"fold\":{\"name\":");
    bsb_put_json_str(&req, fold_spec->name);
    bsb_puts(&req, ",\"params\":[");
    for (size_t i = 0; i < fold_spec->n_params; i++) {
        if (i > 0) bsb_putc(&req, ',');
        bsb_put_json_str(&req, fold_spec->params[i]);
    }
    bsb_puts(&req, "],\"inputs\":[");
    for (size_t i = 0; i < fold_spec->n_inputs; i++) {
        if (i > 0) bsb_putc(&req, ',');
        bsb_put_json_str(&req, fold_spec->inputs[i]);
    }
    bsb_puts(&req, "],\"leaf\":");
    bsb_put_kv_e_obj(&req, fold_spec->leaf, fold_spec->n_leaf);
    bsb_puts(&req, ",\"node\":");
    bsb_put_kv_e_obj(&req, fold_spec->node, fold_spec->n_node);
    if (fold_spec->pre) {
        bsb_puts(&req, ",\"pre\":");
        bsb_put_c(&req, fold_spec->pre);
    }
    if (fold_spec->assume) {
        bsb_puts(&req, ",\"assume\":");
        bsb_put_c(&req, fold_spec->assume);
    }
    bsb_puts(&req, "},\"laws\":[");
    for (size_t i = 0; i < fold_spec->n_laws; i++) {
        if (i > 0) bsb_putc(&req, ',');
        bsb_put_law(&req, &fold_spec->laws[i]);
    }
    bsb_putc(&req, ']');
    if (budget > 0) {
        bsb_puts(&req, ",\"budget\":");
        bsb_put_u64(&req, budget);
    }
    bsb_putc(&req, '}');

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok) {
        gdp_arena_destroy(&scratch);
        return false;
    }

    const char *expected = (fold_spec->n_laws > 0) ? fold_spec->laws[0].name : NULL;
    bool ok = populate_prove_result(bridge, arena, res_j, NULL, expected,
                                    out_res, err_buf, err_cap);
    gdp_arena_destroy(&scratch);
    return ok;
}

bool gdp_bridge_emit_c(gdp_bridge_t *bridge, gdp_arena_t *arena,
                       const gdp_rule_builder_t *rb,
                       const gdp_emit_c_opts_t *opts,
                       gdp_emit_c_result_t *out_res,
                       char *err_buf, size_t err_cap) {
    if (out_res) memset(out_res, 0, sizeof(*out_res));
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !rb || !out_res) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_emit_c");
        return false;
    }

    bool all_proven = opts ? opts->all_proven : false;
    bool allow_unproven = opts ? opts->allow_unproven : false;

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"emit_c\",\"machine\":");
    bsb_put_machine(&req, rb);
    bsb_puts(&req, ",\"laws\":");
    bsb_put_laws_array(&req, rb, false, 0u);
    if (opts && opts->prefix && opts->prefix[0]) {
        bsb_puts(&req, ",\"prefix\":");
        bsb_put_json_str(&req, opts->prefix);
    }
    if (opts && opts->map_capacity > 0) {
        bsb_puts(&req, ",\"map_capacity\":");
        bsb_put_u64(&req, (uint64_t)opts->map_capacity);
    }
    bsb_puts(&req, ",\"provenance_laws\":[");
    for (size_t i = 0; i < rb->n_laws; i++) {
        if (i > 0) bsb_putc(&req, ',');
        bsb_putc(&req, '[');
        bsb_put_json_str(&req, rb->laws[i].name);
        bsb_puts(&req, all_proven ? ",true,true]" : ",false,false]");
    }
    bsb_puts(&req, allow_unproven ? "],\"allow_unproven\":true}" : "],\"allow_unproven\":false}");

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok || !res_j || res_j->kind != GDP_JSON_OBJECT) {
        gdp_arena_destroy(&scratch);
        if (rpc_ok) set_err(err_buf, err_cap, "emit_c returned non-object result");
        return false;
    }

    out_res->source = json_str_to_arena(gdp_json_obj_get(res_j, "source"), arena);
    out_res->digest = json_str_to_arena(gdp_json_obj_get(res_j, "digest"), arena);
    out_res->prefix = json_str_to_arena(gdp_json_obj_get(res_j, "prefix"), arena);
    out_res->macro_prefix = json_str_to_arena(gdp_json_obj_get(res_j, "macro_prefix"), arena);
    out_res->all_proven = json_get_bool(res_j, "all_proven", false);
    out_res->raw_json = json_to_arena_str(res_j, arena);

    gdp_arena_destroy(&scratch);
    return out_res->source != NULL;
}

bool gdp_bridge_emit_lean(gdp_bridge_t *bridge, gdp_arena_t *arena,
                          const char *cert_doc_json, size_t cert_doc_len,
                          const char *module_name,
                          gdp_emit_lean_result_t *out_res,
                          char *err_buf, size_t err_cap) {
    if (out_res) memset(out_res, 0, sizeof(*out_res));
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !cert_doc_json || cert_doc_len == 0u || !out_res) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_emit_lean");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"emit_lean\",\"doc\":");
    bsb_putn(&req, cert_doc_json, cert_doc_len);
    if (module_name && module_name[0]) {
        bsb_puts(&req, ",\"module_name\":");
        bsb_put_json_str(&req, module_name);
    }
    bsb_putc(&req, '}');

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok || !res_j || res_j->kind != GDP_JSON_OBJECT) {
        gdp_arena_destroy(&scratch);
        if (rpc_ok) set_err(err_buf, err_cap, "emit_lean returned non-object result");
        return false;
    }

    uint64_t gc = 0;
    out_res->source = json_str_to_arena(gdp_json_obj_get(res_j, "source"), arena);
    out_res->digest = json_str_to_arena(gdp_json_obj_get(res_j, "digest"), arena);
    out_res->module_name = json_str_to_arena(gdp_json_obj_get(res_j, "module_name"), arena);
    out_res->goal_count = json_get_u64(res_j, "goal_count", &gc) ? (size_t)gc : 0u;
    out_res->all_proven = json_get_bool(res_j, "all_proven", false);
    out_res->raw_json = json_to_arena_str(res_j, arena);

    gdp_arena_destroy(&scratch);
    return out_res->source != NULL && out_res->all_proven;
}

bool gdp_bridge_prove_and_emit_lean(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                    const gdp_rule_builder_t *rb,
                                    const char *module_name, uint64_t budget,
                                    gdp_proof_t *out_proof,
                                    gdp_emit_lean_result_t *out_lean,
                                    char *err_buf, size_t err_cap) {
    if (out_proof) memset(out_proof, 0, sizeof(*out_proof));
    if (out_lean) memset(out_lean, 0, sizeof(*out_lean));
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !rb || !out_proof || !out_lean) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_prove_and_emit_lean");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"prove_laws\",\"machine\":");
    bsb_put_machine(&req, rb);
    bsb_puts(&req, ",\"laws\":");
    bsb_put_laws_array(&req, rb, false, 0u);
    if (budget > 0) {
        bsb_puts(&req, ",\"budget\":");
        bsb_put_u64(&req, budget);
    }
    bsb_putc(&req, '}');

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok || !res_j || res_j->kind != GDP_JSON_OBJECT) {
        gdp_arena_destroy(&scratch);
        if (rpc_ok) set_err(err_buf, err_cap, "prove_laws returned non-object result");
        return false;
    }

    const gdp_json_t *cert_j = gdp_json_obj_get(res_j, "certificate");
    if (!bridge_verify_and_seal_cert(bridge, cert_j, rb, NULL, out_proof, err_buf, err_cap)) {
        gdp_arena_destroy(&scratch);
        return false;
    }

    bridge_sb_t cert_sb;
    bsb_init(&cert_sb);
    bsb_put_json(&cert_sb, cert_j);
    gdp_arena_destroy(&scratch);
    if (cert_sb.oom || !cert_sb.buf || cert_sb.len == 0u) {
        bsb_free(&cert_sb);
        set_err(err_buf, err_cap, "failed to serialize certificate for emit_lean");
        return false;
    }

    bool ok = gdp_bridge_emit_lean(bridge, arena, cert_sb.buf, cert_sb.len,
                                   (module_name && module_name[0]) ? module_name : rb->name,
                                   out_lean, err_buf, err_cap);
    bsb_free(&cert_sb);
    return ok;
}

bool gdp_bridge_emit_lean_handoff(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                  const char *machine_json, size_t machine_json_len,
                                  const char *id, const char *defs,
                                  gdp_lean_handoff_result_t *out_res,
                                  char *err_buf, size_t err_cap) {
    if (out_res) memset(out_res, 0, sizeof(*out_res));
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!bridge || !arena || !machine_json || machine_json_len == 0u || !id || !id[0] || !out_res) {
        set_err(err_buf, err_cap, "invalid arguments to gdp_bridge_emit_lean_handoff");
        return false;
    }

    bridge_sb_t req;
    bsb_init(&req);
    bsb_puts(&req, "{\"op\":\"emit_lean_handoff\",\"machine\":");
    bsb_putn(&req, machine_json, machine_json_len);
    bsb_puts(&req, ",\"id\":");
    bsb_put_json_str(&req, id);
    if (defs && defs[0]) {
        bsb_puts(&req, ",\"defs\":");
        bsb_put_json_str(&req, defs);
    }
    bsb_putc(&req, '}');

    gdp_arena_t scratch;
    gdp_arena_init_heap(&scratch, GDP_DEFAULT_ARENA_LIMIT);
    const gdp_json_t *res_j = NULL;
    bool rpc_ok = bridge_rpc_call(bridge, &req, &scratch, &res_j, err_buf, err_cap);
    bsb_free(&req);
    if (!rpc_ok || !res_j || res_j->kind != GDP_JSON_OBJECT) {
        gdp_arena_destroy(&scratch);
        if (rpc_ok) set_err(err_buf, err_cap, "emit_lean_handoff returned non-object result");
        return false;
    }

    out_res->schema = json_str_to_arena(gdp_json_obj_get(res_j, "schema"), arena);
    out_res->id = json_str_to_arena(gdp_json_obj_get(res_j, "id"), arena);
    out_res->lean_version = json_str_to_arena(gdp_json_obj_get(res_j, "lean_version"), arena);
    out_res->import_module = json_str_to_arena(gdp_json_obj_get(res_j, "import_module"), arena);
    out_res->spec_lean = json_str_to_arena(gdp_json_obj_get(res_j, "spec_lean"), arena);
    out_res->proof_stub_lean = json_str_to_arena(gdp_json_obj_get(res_j, "proof_stub_lean"), arena);
    out_res->verifier_lean = json_str_to_arena(gdp_json_obj_get(res_j, "verifier_lean"), arena);
    out_res->challenge_lean = json_str_to_arena(gdp_json_obj_get(res_j, "challenge_lean"), arena);
    out_res->comparator_json = json_str_to_arena(gdp_json_obj_get(res_j, "comparator_json"), arena);
    out_res->spec_sha256 = json_str_to_arena(gdp_json_obj_get(res_j, "spec_sha256"), arena);
    out_res->challenge_sha256 = json_str_to_arena(gdp_json_obj_get(res_j, "challenge_sha256"), arena);
    out_res->comparator_sha256 = json_str_to_arena(gdp_json_obj_get(res_j, "comparator_sha256"), arena);
    out_res->digest = json_str_to_arena(gdp_json_obj_get(res_j, "digest"), arena);
    out_res->raw_json = json_to_arena_str(res_j, arena);

    gdp_arena_destroy(&scratch);
    return out_res->spec_lean != NULL && out_res->challenge_lean != NULL;
}
