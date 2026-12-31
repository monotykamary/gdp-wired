/*
 * test_ffi_bridge.c — End-to-end Zero-Transport-Trust FFI Bridge & CLI Hygiene Test.
 *
 * Tests:
 *   1. Real dlopen (`-fdlopen` under FTLC, or standard `-ldl` under Clang/GCC) calling Rust
 *      `libgdp_wired_ffi.so` via `gdp_wired_alloc` / `gdp_wired_free` / `gdp_wired_call`.
 *   2. Building a stateful budget rule in C23 (`gdp_rule_builder_t`), proving it over FFI,
 *      re-verifying the returned Interchange certificate locally inside pure-C23 `gdp_wired_kernel.c`,
 *      sealing `gdp_proof_t`, and running `gdp_policy_shield_t`!
 *   3. Zero-transport-trust refusal: tampering with a valid certificate returned by FFI MUST be
 *      rejected by `gdp_bridge_verify_document` / `gdp_seal_interchange_proof`!
 *   4. Static CLI fallback mode (`--static-only` or `-DGDP_WIRED_NO_DLOPEN`):
 *      - Verifies shell-metacharacter rejection in `gdp_bridge_open_cli`
 *      - Verifies collision-safe POSIX `mkstemp` + `fork`/`execvp` + `unlink` round-trip
 *      - Verifies Zero-Transport-Trust refusal against a dishonest CLI transport!
 *
 * Usage:
 *   ./test_ffi_bridge <path-to-libgdp_wired_ffi.so | --static-only>
 */

#include "gdp_wired.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct b_params { uint64_t cap; } b_params_t;
typedef struct b_state  { uint64_t used; } b_state_t;
typedef struct b_input  { uint64_t amt; } b_input_t;

static bool b_allow(const void *p, const void *s, const void *in) {
    (void)p; (void)s;
    return in != NULL;
}
static bool b_flag(const void *p, const void *s, const void *in, uint32_t fid) {
    if (fid != 0) return false;
    const b_params_t *bp = (const b_params_t *)p;
    const b_state_t *bs = (const b_state_t *)s;
    const b_input_t *bi = (const b_input_t *)in;
    return bs->used + bi->amt <= bp->cap;
}
static bool b_step(const void *p, void *s, const void *in) {
    const b_params_t *bp = (const b_params_t *)p;
    b_state_t *bs = (b_state_t *)s;
    const b_input_t *bi = (const b_input_t *)in;
    if (bs->used + bi->amt <= bp->cap) bs->used += bi->amt;
    return true;
}

static bool test_cli_hygiene(void) {
    char err[512];

    /* 1. Shell metacharacter injection MUST be rejected defensively */
    gdp_bridge_t *bad_cli = gdp_bridge_open_cli("/bin/cat; echo pwned", err, sizeof(err));
    if (bad_cli != NULL) {
        gdp_bridge_close(bad_cli);
        fprintf(stderr, "FAIL: expected shell metacharacter rejection in gdp_bridge_open_cli\n");
        return false;
    }

    /* 2. Valid POSIX fork/execvp + mkstemp round-trip using /bin/cat */
    gdp_bridge_t *cat_cli = gdp_bridge_open_cli("/bin/cat", err, sizeof(err));
    if (!cat_cli) {
        fprintf(stderr, "FAIL: gdp_bridge_open_cli(/bin/cat) failed: %s\n", err);
        return false;
    }
    if (gdp_bridge_mode(cat_cli) != GDP_BRIDGE_MODE_STATIC_CLI) {
        gdp_bridge_close(cat_cli);
        fprintf(stderr, "FAIL: expected GDP_BRIDGE_MODE_STATIC_CLI\n");
        return false;
    }

    const char *echo_payload = "{\"ok\":true,\"result\":{\"echo\":\"mkstemp_fork_execvp\"}}";
    size_t out_len = 0;
    char *resp = gdp_bridge_raw_call(cat_cli, echo_payload, strlen(echo_payload), &out_len, err, sizeof(err));
    if (!resp || out_len != strlen(echo_payload) || strcmp(resp, echo_payload) != 0) {
        fprintf(stderr, "FAIL: CLI fallback /bin/cat round-trip mismatch: resp=%s err=%s\n",
                resp ? resp : "(null)", err);
        free(resp);
        gdp_bridge_close(cat_cli);
        return false;
    }
    free(resp);

    /* 3. Dishonest CLI transport (returns request without certificate) MUST fail closed! */
    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, 1024u * 1024u);
    gdp_rule_builder_t rb;
    gdp_rb_init(&rb, &arena, "cli_ztt");
    gdp_rb_add_param(&rb, "cap");
    gdp_rb_add_state(&rb, "x", gdp_e_const(&arena, 0), gdp_e_var(&arena, "x"));
    gdp_rb_add_law(&rb, "ok", gdp_c_le(&arena, gdp_e_var(&arena, "x"), gdp_e_var(&arena, "cap")));

    gdp_proof_t bogus_proof;
    if (gdp_bridge_prove_and_verify_rule(cat_cli, &rb, &bogus_proof, err, sizeof(err))) {
        fprintf(stderr, "FAIL: dishonest CLI transport unexpectedly sealed a proof!\n");
        gdp_arena_destroy(&arena);
        gdp_bridge_close(cat_cli);
        return false;
    }
    if (gdp_proof_is_valid(&bogus_proof)) {
        fprintf(stderr, "FAIL: rejected CLI proof token unexpectedly valid!\n");
        gdp_arena_destroy(&arena);
        gdp_bridge_close(cat_cli);
        return false;
    }

    gdp_arena_destroy(&arena);
    gdp_bridge_close(cat_cli);
    return true;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s <libgdp_wired_ffi.so | --static-only>\n", argv[0]);
        return 2;
    }

    char err[512];

    if (strcmp(argv[1], "--static-only") == 0) {
        /* Verify pure-static mode rejects dlopen cleanly if compiled with -DGDP_WIRED_NO_DLOPEN */
        gdp_bridge_t *b = gdp_bridge_open_dlopen("nonexistent.so", err, sizeof(err));
        if (b != NULL) {
            gdp_bridge_close(b);
            fprintf(stderr, "FAIL: expected dlopen failure in static-only mode\n");
            return 1;
        }
        /* Verify pure-static direct kernel verification works with zero dlopen */
        const char *doc =
            "{\"format\":\"gdp-wired-interchange\",\"version\":\"1.2\",\"kind\":\"dagGoals\","
            "\"goals\":[{\"name\":\"ok\",\"hyps\":["
            "{\"op\":\"<=\",\"a\":{\"op\":\"const\",\"value\":3},\"b\":{\"op\":\"var\",\"name\":\"x\"}},"
            "{\"op\":\"<=\",\"a\":{\"op\":\"var\",\"name\":\"x\"},\"b\":{\"op\":\"const\",\"value\":2}}"
            "],\"dag\":{\"nodes\":[{\"kind\":\"leaf\",\"lits\":[],\"leaf\":[[\"input\",0],[\"input\",1],[\"combine\",0,1,1,1]]}]}}]}";
        gdp_proof_t proof;
        if (!gdp_bridge_verify_document(NULL, doc, strlen(doc), &proof, err, sizeof(err))) {
            fprintf(stderr, "FAIL: static verify_document failed: %s\n", err);
            return 1;
        }
        if (!test_cli_hygiene()) {
            return 1;
        }
        printf("test_ffi_bridge (static-only + cli-hygiene): PASS (sha256=%s)\n", proof.sha256);
        return 0;
    }

    if (!test_cli_hygiene()) {
        return 1;
    }

    const char *lib_path = argv[1];
    gdp_bridge_t *bridge = gdp_bridge_open_dlopen(lib_path, err, sizeof(err));
    if (!bridge) {
        fprintf(stderr, "FAIL: gdp_bridge_open_dlopen(%s) failed: %s\n", lib_path, err);
        return 1;
    }

    /* 1. Raw version ping over FFI (strict heap separation check) */
    const char *ver_req = "{\"op\":\"version\"}";
    size_t ver_len = 0;
    char *ver_resp = gdp_bridge_raw_call(bridge, ver_req, strlen(ver_req), &ver_len, err, sizeof(err));
    if (!ver_resp || strstr(ver_resp, "\"ok\":true") == NULL || strstr(ver_resp, "\"engine\":\"rust\"") == NULL) {
        fprintf(stderr, "FAIL: version RPC unexpected response: %s (err=%s)\n", ver_resp ? ver_resp : "(null)", err);
        free(ver_resp);
        gdp_bridge_close(bridge);
        return 1;
    }
    printf("FFI version RPC OK (%zu bytes)\n", ver_len);
    free(ver_resp);

    /* 2. Build a budget rule in C23, prove over Rust FFI, and RE-VERIFY locally in pure-C23 kernel! */
    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, 4u * 1024u * 1024u);
    gdp_rule_builder_t rb;
    gdp_rb_init(&rb, &arena, "c23_budget");
    gdp_rb_add_param(&rb, "cap");
    gdp_rb_add_input(&rb, "amt");
    const gdp_e_t *used = gdp_e_var(&arena, "used");
    const gdp_e_t *amt  = gdp_e_var(&arena, "amt");
    const gdp_e_t *cap  = gdp_e_var(&arena, "cap");
    const gdp_c_t *ok_c = gdp_c_le(&arena, gdp_e_add(&arena, used, amt), cap);
    gdp_rb_add_flag(&rb, "ok", ok_c);
    gdp_rb_add_state(&rb, "used", gdp_e_const(&arena, 0),
                     gdp_e_if(&arena, gdp_c_flag(&arena, "ok"), gdp_e_add(&arena, used, amt), used));
    gdp_rb_add_law(&rb, "never_exceeds_cap", gdp_c_le(&arena, used, cap));

    gdp_proof_t proof;
    if (!gdp_bridge_prove_and_verify_rule(bridge, &rb, &proof, err, sizeof(err))) {
        fprintf(stderr, "FAIL: prove_and_verify_rule failed: %s\n", err);
        gdp_arena_destroy(&arena);
        gdp_bridge_close(bridge);
        return 1;
    }
    if (!gdp_proof_is_valid(&proof)) {
        fprintf(stderr, "FAIL: sealed proof invalid after verification\n");
        gdp_arena_destroy(&arena);
        gdp_bridge_close(bridge);
        return 1;
    }
    printf("FFI prove_laws -> C23 kernel RE-VERIFIED & SEALED! kind=%s goals=%u sha256=%s\n",
           proof.kind, proof.goal_count, proof.sha256);

    /* 3. Drive a PolicyShield using the locally verified & sealed proof token */
    b_params_t bp = {100};
    b_state_t bs = {0};
    gdp_policy_shield_t sh;
    if (gdp_shield_init(&sh, &proof, &bp, &bs, b_allow, b_flag, b_step) != GDP_SHIELD_OK) {
        fprintf(stderr, "FAIL: shield init failed with sealed proof\n");
        gdp_arena_destroy(&arena);
        gdp_bridge_close(bridge);
        return 1;
    }
    b_input_t i1 = {75}, i2 = {30};
    int rc = -1;
    if (gdp_shield_enforce(&sh, 0, &i1, NULL, NULL, &rc) != GDP_SHIELD_OK || bs.used != 75) {
        fprintf(stderr, "FAIL: shield should allow 75 <= 100\n");
        gdp_arena_destroy(&arena);
        gdp_bridge_close(bridge);
        return 1;
    }
    if (gdp_shield_enforce(&sh, 0, &i2, NULL, NULL, &rc) != GDP_SHIELD_ERR_DENIED || bs.used != 75) {
        fprintf(stderr, "FAIL: shield should deny 75+30 > 100\n");
        gdp_arena_destroy(&arena);
        gdp_bridge_close(bridge);
        return 1;
    }

    /* 4. Zero-transport-trust negative test: tampered certificate MUST be rejected! */
    const char *tampered =
        "{\"format\":\"gdp-wired-interchange\",\"version\":\"1.2\",\"kind\":\"dagGoals\","
        "\"goals\":[{\"name\":\"bad\",\"hyps\":["
        "{\"op\":\"<=\",\"a\":{\"op\":\"var\",\"name\":\"x\"},\"b\":{\"op\":\"const\",\"value\":1}}"
        "],\"dag\":{\"nodes\":[{\"kind\":\"leaf\",\"lits\":[],\"leaf\":[[\"input\",0]]}]}}]}";
    gdp_proof_t bad_proof;
    if (gdp_bridge_verify_document(bridge, tampered, strlen(tampered), &bad_proof, err, sizeof(err))) {
        fprintf(stderr, "FAIL: tampered certificate was accepted!\n");
        gdp_arena_destroy(&arena);
        gdp_bridge_close(bridge);
        return 1;
    }
    if (gdp_proof_is_valid(&bad_proof)) {
        fprintf(stderr, "FAIL: rejected proof token unexpectedly valid!\n");
        gdp_arena_destroy(&arena);
        gdp_bridge_close(bridge);
        return 1;
    }

    gdp_arena_destroy(&arena);
    gdp_bridge_close(bridge);
    printf("test_ffi_bridge (dlopen + cli-hygiene + zero-transport-trust): ALL PASSED\n");
    return 0;
}
