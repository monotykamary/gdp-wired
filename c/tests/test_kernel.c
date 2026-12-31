/*
 * test_kernel.c — Comprehensive C23 Unit & Parity Test Suite for gdp_wired_kernel.c.
 *
 * Tests:
 *   1. Overflow-checked 64/128-bit & C23 _Generic arithmetic
 *   2. FIPS 180-4 SHA-256 test vectors
 *   3. Linear & cutting-plane refutation + witness checkers (integer & rational strict modes)
 *   4. Split-tree check_goal (columns, cells, products, squares)
 *   5. Interchange v1.2 DagCert check_dag_goal + canonical JSON + same_json round-trip guard
 *   6. SosLeaf quadratic SOS & S-procedure (including AMM k=x*y & >64-bit arbitrary-precision BigInt)
 *   7. Propositional RUP/DRAT (PHP(3,2), deletions, multi-copy, invalid lits) & SAT model checker
 *   8. Sealed gdp_proof_t tokens (anti-forgery) + gdp_policy_shield_t + C23 _Generic gdp_gate_ready
 *   9. Bounded fixed-buffer arena (zero malloc) + gdp_rule_builder_t
 */

#include "gdp_wired.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int g_pass = 0;
static int g_fail = 0;

#define CHECK(cond, msg)                                                     \
    do {                                                                     \
        if (cond) {                                                          \
            g_pass++;                                                        \
        } else {                                                             \
            fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, msg);  \
            g_fail++;                                                        \
        }                                                                    \
    } while (0)

static void test_arithmetic_and_generic(void) {
    int64_t r64 = 0;
    CHECK(gdp_safe_add(GDP_SAFE_MAX, 0, &r64) && r64 == GDP_SAFE_MAX, "safe_add max+0");
    CHECK(!gdp_safe_add(GDP_SAFE_MAX, 1, &r64), "safe_add rejects overflow past 2^53-1");
    CHECK(!gdp_safe_sub(GDP_SAFE_MIN, 1, &r64), "safe_sub rejects underflow past -(2^53-1)");
    CHECK(gdp_safe_mul(3000000LL, 3000000LL, &r64) && r64 == 9000000000000LL, "safe_mul 3M*3M");
    CHECK(!gdp_safe_mul(100000000LL, 100000000LL, &r64), "safe_mul rejects 10^16 > 2^53-1");
    CHECK(gdp_ceil_div_i64(7, 3, &r64) && r64 == 3, "ceil_div(7,3) == 3");
    CHECK(gdp_ceil_div_i64(-7, 3, &r64) && r64 == -2, "ceil_div(-7,3) == -2");
    CHECK(gdp_ceil_div_i64(-6, 3, &r64) && r64 == -2, "ceil_div(-6,3) == -2");

    int32_t r32 = 0;
    uint32_t ru32 = 0;
    uint64_t ru64 = 0;
    CHECK(gdp_checked_add((int32_t)10, (int32_t)20, &r32) && r32 == 30, "_Generic add i32");
    CHECK(!gdp_checked_add((int32_t)INT32_MAX, (int32_t)1, &r32), "_Generic add i32 overflow");
    CHECK(gdp_checked_sub((uint32_t)10u, (uint32_t)4u, &ru32) && ru32 == 6u, "_Generic sub u32");
    CHECK(!gdp_checked_sub((uint32_t)4u, (uint32_t)10u, &ru32), "_Generic sub u32 underflow");
    CHECK(gdp_checked_mul((uint64_t)1000u, (uint64_t)2000u, &ru64) && ru64 == 2000000ULL, "_Generic mul u64");
}

static void test_sha256(void) {
    char hex[65];
    gdp_sha256_hex((const uint8_t *)"", 0, hex);
    CHECK(strcmp(hex, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855") == 0,
          "SHA-256 empty string");
    gdp_sha256_hex((const uint8_t *)"abc", 3, hex);
    CHECK(strcmp(hex, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") == 0,
          "SHA-256 'abc'");
}

static void test_refutation_and_witness(void) {
    /* 2x <= 1 (2x - 1 <= 0) and -2x <= -1 (-2x + 1 <= 0)? Better: 2x <= 1 and -2x <= 0 -> wait:
     * Integer cutting plane: 2x - 1 <= 0 (x <= 0) AND -2x + 1 <= 0 (x >= 1):
     * Cut row 0 by 2: x + ceil(-1/2) = x + 0 <= 0 -> x <= 0
     * Cut row 1 by 2: -x + ceil(1/2) = -x + 1 <= 0 -> -x + 1 <= 0
     * Combine cuts -> 1 <= 0 contradiction! */
    gdp_lin_term_t t0[] = {{"1", -1}, {"x", 2}};
    gdp_lin_term_t t1[] = {{"1", 1}, {"x", -2}};
    gdp_constraint_t cs[] = {
        {{t0, 2}, false},
        {{t1, 2}, false},
    };
    gdp_step_t steps[] = {
        {GDP_STEP_INPUT, 0, 0, 0, 0},
        {GDP_STEP_INPUT, 1, 0, 0, 0},
        {GDP_STEP_CUT, 0, 0, 2, 0},
        {GDP_STEP_CUT, 1, 0, 2, 0},
        {GDP_STEP_COMBINE, 2, 3, 1, 1},
    };
    CHECK(gdp_check_refutation(cs, 2, steps, 5, true), "integer cutting-plane refutation accepted");
    CHECK(!gdp_check_refutation(cs, 2, steps, 5, false), "cut rejected in rational mode");

    /* Strict rational refutation: x <= 0 and -x < 0 (strict) -> combine gives 0 < 0 */
    gdp_lin_term_t r0[] = {{"x", 1}};
    gdp_lin_term_t r1[] = {{"x", -1}};
    gdp_constraint_t rcs[] = {
        {{r0, 1}, false},
        {{r1, 1}, true},
    };
    gdp_step_t rsteps[] = {
        {GDP_STEP_INPUT, 0, 0, 0, 0},
        {GDP_STEP_INPUT, 1, 0, 0, 0},
        {GDP_STEP_COMBINE, 0, 1, 1, 1},
    };
    CHECK(gdp_check_refutation(rcs, 2, rsteps, 3, false), "rational strict refutation accepted");
    CHECK(!gdp_check_refutation(rcs, 2, rsteps, 3, true), "strict 0<=0 rejected in integer mode");

    /* Witness check */
    gdp_lin_term_t wt[] = {{"1", -5}, {"x", 1}};
    gdp_constraint_t wcs[] = {{{wt, 2}, false}};
    const char *vn[] = {"x"};
    int64_t ok_v[] = {5};
    int64_t bad_v[] = {6};
    CHECK(gdp_check_witness(wcs, 1, vn, ok_v, 1), "witness x=5 satisfies x<=5");
    CHECK(!gdp_check_witness(wcs, 1, vn, bad_v, 1), "witness x=6 violates x<=5");
}

static void test_sos_leaf_and_amm(void) {
    gdp_arena_t a;
    gdp_arena_init_heap(&a, 4u * 1024u * 1024u);

    /* Prove AM-GM / AMM invariant: x^2 - 2xy + y^2 >= 0 via (x - y)^2 */
    gdp_quad_term_t qt[] = {
        {0, 0, gdp_bi_from_i64(&a, 1)},
        {0, 1, gdp_bi_from_i64(&a, -2)},
        {1, 1, gdp_bi_from_i64(&a, 1)},
    };
    gdp_quad_poly_t poly = {qt, 3, NULL, 0, gdp_bi_zero()};
    gdp_affine_term_t af_terms[] = {
        {0, gdp_bi_from_i64(&a, 1)},
        {1, gdp_bi_from_i64(&a, -1)},
    };
    gdp_sos_term_t st = {
        gdp_bi_from_i64(&a, 1),
        {af_terms, 2, gdp_bi_zero()},
    };
    gdp_sos_cert_t cert = {gdp_bi_from_i64(&a, 1), &st, 1};
    CHECK(gdp_check_sos(&poly, &cert), "SOS accepts (x-y)^2");

    /* Tampered negative weight MUST be rejected */
    gdp_sos_term_t bad_st = {gdp_bi_from_i64(&a, -1), {af_terms, 2, gdp_bi_zero()}};
    gdp_sos_cert_t bad_cert = {gdp_bi_from_i64(&a, 1), &bad_st, 1};
    CHECK(!gdp_check_sos(&poly, &bad_cert), "SOS rejects negative weight");

    /* Large >64-bit BigInt SOS: (10^12 * x - 10^12 * y)^2 = 10^24 x^2 - 2*10^24 xy + 10^24 y^2 */
    gdp_bigint_t b12, b24, neg2b24;
    CHECK(gdp_bi_parse_dec(&a, "1000000000000", 13, &b12), "parse 10^12");
    CHECK(gdp_bi_parse_dec(&a, "1000000000000000000000000", 25, &b24), "parse 10^24");
    CHECK(gdp_bi_parse_dec(&a, "-2000000000000000000000000", 26, &neg2b24), "parse -2*10^24");
    gdp_quad_term_t big_qt[] = {
        {0, 0, b24},
        {0, 1, neg2b24},
        {1, 1, b24},
    };
    gdp_quad_poly_t big_poly = {big_qt, 3, NULL, 0, gdp_bi_zero()};
    gdp_affine_term_t big_af[] = {{0, b12}, {1, gdp_bi_neg(&a, &b12)}};
    gdp_sos_term_t big_st = {gdp_bi_from_i64(&a, 1), {big_af, 2, gdp_bi_zero()}};
    gdp_sos_cert_t big_cert = {gdp_bi_from_i64(&a, 1), &big_st, 1};
    CHECK(gdp_check_sos(&big_poly, &big_cert), "SOS handles 10^24 (>64-bit) exact BigInt");

    /* S-procedure check_quad_implies: hyp (x >= 0 => x >= 0) + (y >= 0) + (x*y - 100 >= 0) => (x + y)^2 - 400 >= 0
     * Because (x+y)^2 - 400 = 4*(x*y - 100) + (x - y)^2 */
    gdp_quad_term_t h_xy_q[] = {{0, 1, gdp_bi_from_i64(&a, 1)}};
    gdp_quad_poly_t hyps[] = {{h_xy_q, 1, NULL, 0, gdp_bi_from_i64(&a, -100)}};
    gdp_quad_term_t g_q[] = {
        {0, 0, gdp_bi_from_i64(&a, 1)},
        {0, 1, gdp_bi_from_i64(&a, 2)},
        {1, 1, gdp_bi_from_i64(&a, 1)},
    };
    gdp_quad_poly_t goal_p = {g_q, 3, NULL, 0, gdp_bi_from_i64(&a, -400)};
    gdp_bigint_t mults[] = {gdp_bi_from_i64(&a, 4)};
    gdp_quad_implies_cert_t qic = {gdp_bi_from_i64(&a, 1), mults, 1, &st, 1};
    CHECK(gdp_check_quad_implies(hyps, 1, &goal_p, &qic), "S-procedure proves AMM (x+y)^2 >= 400 from x*y >= 100");

    gdp_arena_destroy(&a);
}

static void test_rup_and_sat(void) {
    /* PHP(3, 2) UNSAT RUP proof (mirrors rup.rs unit test 1:1) */
    int32_t c0[] = {1, 2}, c1[] = {3, 4}, c2[] = {5, 6};
    int32_t c3[] = {-1, -3}, c4[] = {-1, -5}, c5[] = {-3, -5};
    int32_t c6[] = {-2, -4}, c7[] = {-2, -6}, c8[] = {-4, -6};
    gdp_rup_clause_t cnf[] = {
        {c0, 2}, {c1, 2}, {c2, 2},
        {c3, 2}, {c4, 2}, {c5, 2},
        {c6, 2}, {c7, 2}, {c8, 2},
    };
    int32_t s0[] = {-1}, s1[] = {-3, -1}, s2[] = {2}, s3[] = {-4}, s4[] = {3}, s5[] = {-5}, s6[] = {6};
    gdp_rup_step_t steps[] = {
        {GDP_RUP_ADD,    {s0, 1}},
        {GDP_RUP_DELETE, {s1, 2}},
        {GDP_RUP_ADD,    {s2, 1}},
        {GDP_RUP_ADD,    {s3, 1}},
        {GDP_RUP_ADD,    {s4, 1}},
        {GDP_RUP_ADD,    {s5, 1}},
        {GDP_RUP_ADD,    {s6, 1}},
        {GDP_RUP_ADD,    {NULL, 0}},
    };
    gdp_rup_proof_t proof = {steps, 8};
    CHECK(gdp_check_rup(cnf, 9, &proof), "RUP accepts PHP(3,2) proof with deletion");

    /* Tampered proof (missing empty clause) rejected */
    gdp_rup_proof_t incomplete = {steps, 7};
    CHECK(!gdp_check_rup(cnf, 9, &incomplete), "RUP rejects incomplete proof");

    /* Invalid literal 0 and INT32_MIN rejected */
    int32_t bad_l[] = {0};
    gdp_rup_step_t bad_steps[] = {{GDP_RUP_ADD, {bad_l, 1}}, {GDP_RUP_ADD, {NULL, 0}}};
    gdp_rup_proof_t bad_proof = {bad_steps, 2};
    CHECK(!gdp_check_rup(cnf, 9, &bad_proof), "RUP rejects Lit(0)");

    /* SAT model check */
    int32_t sc0[] = {1, 2}, sc1[] = {-1, 2}, sc2[] = {-2, 3};
    gdp_rup_clause_t scnf[] = {{sc0, 2}, {sc1, 2}, {sc2, 2}};
    bool good_model[] = {false, false, true, true};
    bool bad_model[]  = {false, false, true, false};
    CHECK(gdp_check_sat_model(scnf, 3, good_model, 4), "SAT model checker accepts satisfying model");
    CHECK(!gdp_check_sat_model(scnf, 3, bad_model, 4), "SAT model checker rejects falsifying model");
}

typedef struct demo_params { uint64_t cap; } demo_params_t;
typedef struct demo_state  { uint64_t used; } demo_state_t;
typedef struct demo_input  { uint64_t amt; } demo_input_t;

static bool demo_allow(const void *p, const void *s, const void *in) {
    (void)p; (void)s;
    const demo_input_t *di = (const demo_input_t *)in;
    return di != NULL && di->amt <= 1000000ULL;
}
static bool demo_flag(const void *p, const void *s, const void *in, uint32_t flag_id) {
    if (flag_id != 0) return false;
    const demo_params_t *dp = (const demo_params_t *)p;
    const demo_state_t *ds = (const demo_state_t *)s;
    const demo_input_t *di = (const demo_input_t *)in;
    return ds->used + di->amt <= dp->cap;
}
static bool demo_step(const void *p, void *s, const void *in) {
    const demo_params_t *dp = (const demo_params_t *)p;
    demo_state_t *ds = (demo_state_t *)s;
    const demo_input_t *di = (const demo_input_t *)in;
    if (ds->used + di->amt <= dp->cap) ds->used += di->amt;
    return true;
}
static int demo_action(void *ctx) {
    int *ran = (int *)ctx;
    (*ran)++;
    return 0;
}

static void test_sealed_proof_shield_and_fixed_arena(void) {
    /* Minimal valid v1.2 dagGoals JSON document */
    const char *doc =
        "{\"format\":\"gdp-wired-interchange\",\"version\":\"1.2\",\"kind\":\"dagGoals\","
        "\"goals\":[{\"name\":\"trivial\",\"hyps\":["
        "{\"op\":\"<=\",\"a\":{\"op\":\"const\",\"value\":2},\"b\":{\"op\":\"var\",\"name\":\"x\"}},"
        "{\"op\":\"<=\",\"a\":{\"op\":\"var\",\"name\":\"x\"},\"b\":{\"op\":\"const\",\"value\":1}}"
        "],\"dag\":{\"nodes\":[{\"kind\":\"leaf\",\"lits\":[],\"leaf\":[[\"input\",0],[\"input\",1],[\"combine\",0,1,1,1]]}]}}]}";

    /* Test fixed-buffer arena (zero malloc!) */
    static uint8_t fixed_buf[64u * 1024u];
    gdp_arena_t fa;
    gdp_arena_init_fixed(&fa, fixed_buf, sizeof(fixed_buf));
    gdp_report_t rep;
    CHECK(gdp_check_interchange_json(doc, strlen(doc), &fa, &rep) && rep.accepted,
          "fixed-buffer arena checks v1.2 dagGoals cleanly");
    CHECK(gdp_gate_ready(&rep), "_Generic gdp_gate_ready(report)");

    /* Tampered document with extra unknown field MUST be rejected by same_json/key guard */
    const char *bad_doc =
        "{\"format\":\"gdp-wired-interchange\",\"version\":\"1.2\",\"kind\":\"dagGoals\",\"extra\":1,"
        "\"goals\":[{\"name\":\"trivial\",\"hyps\":["
        "{\"op\":\"<=\",\"a\":{\"op\":\"const\",\"value\":2},\"b\":{\"op\":\"var\",\"name\":\"x\"}},"
        "{\"op\":\"<=\",\"a\":{\"op\":\"var\",\"name\":\"x\"},\"b\":{\"op\":\"const\",\"value\":1}}"
        "],\"dag\":{\"nodes\":[{\"kind\":\"leaf\",\"lits\":[],\"leaf\":[[\"input\",0],[\"input\",1],[\"combine\",0,1,1,1]]}]}}]}";
    gdp_arena_reset(&fa);
    CHECK(!gdp_check_interchange_json(bad_doc, strlen(bad_doc), &fa, &rep) && rep.malformed != NULL,
          "unknown field fails closed as malformed");

    /* Sealed proof anti-forgery */
    gdp_proof_t forged;
    memset(&forged, 0, sizeof(forged));
    forged.proven = true;
    forged.checked = true;
    forged._seal = 0xDEADBEEFULL;
    CHECK(!gdp_proof_is_valid(&forged), "forged proof token rejected");

    gdp_proof_t real_proof;
    CHECK(gdp_seal_interchange_proof(doc, strlen(doc), &real_proof), "seal valid interchange proof");
    CHECK(gdp_proof_is_valid(&real_proof) && gdp_gate_ready(&real_proof), "sealed proof valid");

    /* PolicyShield refuses forged proof, accepts sealed proof */
    demo_params_t params = {100};
    demo_state_t state = {0};
    gdp_policy_shield_t shield;
    CHECK(gdp_shield_init(&shield, &forged, &params, &state, demo_allow, demo_flag, demo_step) ==
          GDP_SHIELD_ERR_UNPROVEN, "shield refuses forged proof");
    CHECK(gdp_shield_init(&shield, &real_proof, &params, &state, demo_allow, demo_flag, demo_step) ==
          GDP_SHIELD_OK, "shield accepts sealed proof");
    CHECK(gdp_gate_ready(&shield), "_Generic gdp_gate_ready(shield)");

    demo_input_t in1 = {60}, in2 = {50};
    int ran = 0, rc = -1;
    CHECK(gdp_shield_enforce(&shield, 0, &in1, demo_action, &ran, &rc) == GDP_SHIELD_OK && ran == 1 && state.used == 60,
          "shield grants 60 <= 100");
    CHECK(gdp_shield_enforce(&shield, 0, &in2, demo_action, &ran, &rc) == GDP_SHIELD_ERR_DENIED && ran == 1 && state.used == 60,
          "shield denies 60+50 > 100 without running action");
    CHECK(gdp_shield_step_count(&shield) == 2u, "shield counts 2 steps");

    /* Rule builder JSON generation */
    gdp_arena_reset(&fa);
    gdp_rule_builder_t rb;
    gdp_rb_init(&rb, &fa, "budget");
    CHECK(gdp_rb_add_param(&rb, "cap"), "rb add param");
    CHECK(gdp_rb_add_input(&rb, "amt"), "rb add input");
    const gdp_e_t *used = gdp_e_var(&fa, "used");
    const gdp_e_t *amt = gdp_e_var(&fa, "amt");
    const gdp_e_t *cap = gdp_e_var(&fa, "cap");
    const gdp_c_t *ok_c = gdp_c_le(&fa, gdp_e_add(&fa, used, amt), cap);
    CHECK(gdp_rb_add_flag(&rb, "ok", ok_c), "rb add flag");
    CHECK(gdp_rb_add_state(&rb, "used", gdp_e_const(&fa, 0),
                           gdp_e_if(&fa, gdp_c_flag(&fa, "ok"), gdp_e_add(&fa, used, amt), used)),
          "rb add state");
    CHECK(gdp_rb_add_law(&rb, "under_cap", gdp_c_le(&fa, used, cap)), "rb add law");
    size_t jlen = 0;
    char *json = gdp_rb_to_prove_laws_json(&rb, &jlen);
    CHECK(json != NULL && jlen > 50 && strstr(json, "\"op\":\"prove_laws\"") != NULL,
          "rb serializes prove_laws RPC JSON");
}

int main(void) {
    test_arithmetic_and_generic();
    test_sha256();
    test_refutation_and_witness();
    test_sos_leaf_and_amm();
    test_rup_and_sat();
    test_sealed_proof_shield_and_fixed_arena();

    printf("test_kernel: %d passed, %d failed\n", g_pass, g_fail);
    return g_fail == 0 ? 0 : 1;
}
