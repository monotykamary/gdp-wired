/*
 * gdp_wired.h — Pure ISO C23 Zero-Solver-Trust Kernel, Interchange v1.2 Checker,
 *               Runtime Policy Shield, and Rule Builder SDK.
 *
 * Source-first design: zero external link-time dependencies.
 * Compiles cleanly under:
 *   - FTLC (`ftlc -O3`, `-Wall -Wextra -Werror`, `-fsanitize=undefined`, `-fhardened`)
 *   - Clang (`clang -std=c23 -Wall -Wextra -Werror`)
 *   - GCC (`gcc -std=c23 -Wall -Wextra -Werror`)
 *   - C++23 / C++26 (`extern "C"`, used directly by `c/ftlc-plugin/gdp_plugin.cpp`)
 */
#ifndef GDP_WIRED_H
#define GDP_WIRED_H

#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define GDP_SDK_VERSION "0.78.0"
#define GDP_INTERCHANGE_FORMAT "gdp-wired-interchange"
#define GDP_SAFE_MAX ((int64_t)9007199254740991LL)
#define GDP_SAFE_MIN (-GDP_SAFE_MAX)
#define GDP_DEFAULT_ARENA_LIMIT ((size_t)(128u * 1024u * 1024u))
#define GDP_MAX_JSON_DEPTH 128u
#define GDP_MAX_RUP_VARS 16000000u

/* =========================================================================
 * Bounded Arena Allocator (fixed buffer OR heap-backed chunks)
 * ========================================================================= */

typedef struct gdp_arena_chunk gdp_arena_chunk_t;

typedef struct gdp_arena {
    gdp_arena_chunk_t *head;
    uint8_t *fixed_buf;
    size_t fixed_cap;
    size_t fixed_used;
    size_t total_allocated;
    size_t max_bytes;
    bool oom;
    bool is_fixed;
} gdp_arena_t;

void gdp_arena_init_heap(gdp_arena_t *arena, size_t max_bytes);
void gdp_arena_init_fixed(gdp_arena_t *arena, void *buf, size_t cap);
void gdp_arena_reset(gdp_arena_t *arena);
void gdp_arena_destroy(gdp_arena_t *arena);
void *gdp_arena_alloc(gdp_arena_t *arena, size_t size, size_t align);
void *gdp_arena_calloc(gdp_arena_t *arena, size_t count, size_t size);
char *gdp_arena_strdup(gdp_arena_t *arena, const char *s);
char *gdp_arena_strndup(gdp_arena_t *arena, const char *s, size_t n);

/* =========================================================================
 * Portable Overflow-Checked 64-bit & 128-bit Arithmetic
 * ========================================================================= */

#if defined(__SIZEOF_INT128__)
__extension__ typedef __int128 gdp_i128_t;
__extension__ typedef unsigned __int128 gdp_u128_t;
#endif

static inline bool gdp_is_safe_int(int64_t v) {
    return v >= GDP_SAFE_MIN && v <= GDP_SAFE_MAX;
}

static inline bool gdp_safe_add(int64_t a, int64_t b, int64_t *out) {
    if (!gdp_is_safe_int(a) || !gdp_is_safe_int(b)) return false;
#if defined(__SIZEOF_INT128__)
    gdp_i128_t sum = (gdp_i128_t)a + (gdp_i128_t)b;
    if (sum < (gdp_i128_t)GDP_SAFE_MIN || sum > (gdp_i128_t)GDP_SAFE_MAX) {
        return false;
    }
    if (out) *out = (int64_t)sum;
    return true;
#else
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) return false;
    int64_t sum = a + b;
    if (!gdp_is_safe_int(sum)) return false;
    if (out) *out = sum;
    return true;
#endif
}

static inline bool gdp_safe_sub(int64_t a, int64_t b, int64_t *out) {
    if (!gdp_is_safe_int(a) || !gdp_is_safe_int(b)) return false;
    return gdp_safe_add(a, -b, out);
}

static inline bool gdp_safe_mul(int64_t a, int64_t b, int64_t *out) {
    if (!gdp_is_safe_int(a) || !gdp_is_safe_int(b)) return false;
#if defined(__SIZEOF_INT128__)
    gdp_i128_t prod = (gdp_i128_t)a * (gdp_i128_t)b;
    if (prod < (gdp_i128_t)GDP_SAFE_MIN || prod > (gdp_i128_t)GDP_SAFE_MAX) {
        return false;
    }
    if (out) *out = (int64_t)prod;
    return true;
#else
    if (a == 0 || b == 0) {
        if (out) *out = 0;
        return true;
    }
    uint64_t ua = a < 0 ? (uint64_t)(-(a + 1)) + 1ULL : (uint64_t)a;
    uint64_t ub = b < 0 ? (uint64_t)(-(b + 1)) + 1ULL : (uint64_t)b;
    if (ua > (uint64_t)GDP_SAFE_MAX / ub) return false;
    uint64_t up = ua * ub;
    int64_t signed_p = ((a < 0) ^ (b < 0)) ? -(int64_t)up : (int64_t)up;
    if (!gdp_is_safe_int(signed_p)) return false;
    if (out) *out = signed_p;
    return true;
#endif
}

static inline bool gdp_safe_u64_add(uint64_t a, uint64_t b, uint64_t *out) {
    if (a > (uint64_t)GDP_SAFE_MAX || b > (uint64_t)GDP_SAFE_MAX) return false;
    if (a > (uint64_t)GDP_SAFE_MAX - b) return false;
    if (out) *out = a + b;
    return true;
}

static inline uint64_t gdp_sat_u64_sub(uint64_t a, uint64_t b) {
    return a >= b ? (a - b) : 0ULL;
}

static inline bool gdp_safe_u64_mul(uint64_t a, uint64_t b, uint64_t *out) {
    if (a > (uint64_t)GDP_SAFE_MAX || b > (uint64_t)GDP_SAFE_MAX) return false;
    if (a == 0 || b == 0) {
        if (out) *out = 0;
        return true;
    }
    if (a > (uint64_t)GDP_SAFE_MAX / b) return false;
    if (out) *out = a * b;
    return true;
}

static inline bool gdp_ceil_div_i64(int64_t a, int64_t g, int64_t *out) {
    if (g <= 0 || !gdp_is_safe_int(a) || !gdp_is_safe_int(g)) return false;
    int64_t q = a / g;
    int64_t r = a % g;
    if (r > 0) {
        if (!gdp_safe_add(q, 1, &q)) return false;
    }
    if (!gdp_is_safe_int(q)) return false;
    if (out) *out = q;
    return true;
}

/* Checked 32-bit/64-bit wrappers for C23 _Generic dispatch */
static inline bool gdp_checked_add_i32(int32_t a, int32_t b, int32_t *out) {
    int64_t s = (int64_t)a + (int64_t)b;
    if (s < INT32_MIN || s > INT32_MAX) return false;
    if (out) *out = (int32_t)s;
    return true;
}
static inline bool gdp_checked_add_u32(uint32_t a, uint32_t b, uint32_t *out) {
    if (b > UINT32_MAX - a) return false;
    if (out) *out = a + b;
    return true;
}
static inline bool gdp_checked_sub_i32(int32_t a, int32_t b, int32_t *out) {
    int64_t d = (int64_t)a - (int64_t)b;
    if (d < INT32_MIN || d > INT32_MAX) return false;
    if (out) *out = (int32_t)d;
    return true;
}
static inline bool gdp_checked_sub_u32(uint32_t a, uint32_t b, uint32_t *out) {
    if (a < b) return false;
    if (out) *out = a - b;
    return true;
}
static inline bool gdp_checked_mul_i32(int32_t a, int32_t b, int32_t *out) {
    int64_t p = (int64_t)a * (int64_t)b;
    if (p < INT32_MIN || p > INT32_MAX) return false;
    if (out) *out = (int32_t)p;
    return true;
}
static inline bool gdp_checked_mul_u32(uint32_t a, uint32_t b, uint32_t *out) {
    uint64_t p = (uint64_t)a * (uint64_t)b;
    if (p > UINT32_MAX) return false;
    if (out) *out = (uint32_t)p;
    return true;
}
static inline bool gdp_checked_sub_u64(uint64_t a, uint64_t b, uint64_t *out) {
    if (a < b) return false;
    if (out) *out = a - b;
    return true;
}

#ifndef __cplusplus
#define gdp_checked_add(a, b, out) \
    _Generic((a),                  \
        int32_t: gdp_checked_add_i32, \
        uint32_t: gdp_checked_add_u32, \
        int64_t: gdp_safe_add,     \
        uint64_t: gdp_safe_u64_add \
    )((a), (b), (out))

#define gdp_checked_sub(a, b, out) \
    _Generic((a),                  \
        int32_t: gdp_checked_sub_i32, \
        uint32_t: gdp_checked_sub_u32, \
        int64_t: gdp_safe_sub,     \
        uint64_t: gdp_checked_sub_u64 \
    )((a), (b), (out))

#define gdp_checked_mul(a, b, out) \
    _Generic((a),                  \
        int32_t: gdp_checked_mul_i32, \
        uint32_t: gdp_checked_mul_u32, \
        int64_t: gdp_safe_mul,     \
        uint64_t: gdp_safe_u64_mul \
    )((a), (b), (out))
#endif

/* =========================================================================
 * Exact Arbitrary-Precision Signed Integer (for SosLeaf & Rational QGoal)
 * ========================================================================= */

typedef struct gdp_bigint {
    int8_t sign;      /* -1, 0, +1 */
    size_t len;       /* number of 32-bit limbs (little-endian) */
    uint32_t *limbs;  /* arena-owned */
} gdp_bigint_t;

gdp_bigint_t gdp_bi_zero(void);
gdp_bigint_t gdp_bi_from_i64(gdp_arena_t *a, int64_t v);
bool gdp_bi_parse_dec(gdp_arena_t *a, const char *s, size_t len, gdp_bigint_t *out);
bool gdp_bi_to_i64(const gdp_bigint_t *x, int64_t *out);
bool gdp_bi_is_zero(const gdp_bigint_t *x);
bool gdp_bi_is_pos(const gdp_bigint_t *x);
bool gdp_bi_is_neg(const gdp_bigint_t *x);
int gdp_bi_cmp(const gdp_bigint_t *x, const gdp_bigint_t *y);
gdp_bigint_t gdp_bi_neg(gdp_arena_t *a, const gdp_bigint_t *x);
gdp_bigint_t gdp_bi_add(gdp_arena_t *a, const gdp_bigint_t *x, const gdp_bigint_t *y);
gdp_bigint_t gdp_bi_sub(gdp_arena_t *a, const gdp_bigint_t *x, const gdp_bigint_t *y);
gdp_bigint_t gdp_bi_mul(gdp_arena_t *a, const gdp_bigint_t *x, const gdp_bigint_t *y);

/* =========================================================================
 * Pure-C23 FIPS 180-4 SHA-256
 * ========================================================================= */

void gdp_sha256(const uint8_t *data, size_t len, uint8_t out_digest[32]);
void gdp_sha256_hex(const uint8_t *data, size_t len, char out_hex[65]);

/* =========================================================================
 * Strict RFC 8259 JSON DOM & Canonical Comparison
 * ========================================================================= */

typedef enum gdp_json_kind {
    GDP_JSON_NULL = 0,
    GDP_JSON_BOOL,
    GDP_JSON_INT,
    GDP_JSON_DOUBLE,
    GDP_JSON_STRING,
    GDP_JSON_ARRAY,
    GDP_JSON_OBJECT
} gdp_json_kind_t;

typedef struct gdp_json gdp_json_t;

typedef struct gdp_json_kv {
    char *key;
    size_t key_len;
    gdp_json_t *val;
} gdp_json_kv_t;

struct gdp_json {
    gdp_json_kind_t kind;
    union {
        bool b;
        int64_t i;
        double d;
        struct {
            char *ptr;
            size_t len;
        } s;
        struct {
            gdp_json_t **items;
            size_t len;
        } arr;
        struct {
            gdp_json_kv_t *entries;
            size_t len;
        } obj;
    } u;
};

bool gdp_json_parse(const char *src, size_t len, gdp_arena_t *arena, gdp_json_t **out,
                    char *err_buf, size_t err_cap);
bool gdp_same_json(const gdp_json_t *a, const gdp_json_t *b);
const gdp_json_t *gdp_json_obj_get(const gdp_json_t *obj, const char *key);

/* =========================================================================
 * Trusted Kernel IR: Linear Forms, Derivations, Expressions, Conditions
 * ========================================================================= */

typedef struct gdp_lin_term {
    const char *key;
    int64_t coef;
} gdp_lin_term_t;

typedef struct gdp_lin {
    gdp_lin_term_t *terms;
    size_t len;
} gdp_lin_t;

typedef struct gdp_constraint {
    gdp_lin_t lin;
    bool strict;
} gdp_constraint_t;

typedef enum gdp_step_kind {
    GDP_STEP_INPUT = 0,
    GDP_STEP_COMBINE,
    GDP_STEP_CUT
} gdp_step_kind_t;

typedef struct gdp_step {
    gdp_step_kind_t kind;
    size_t index;   /* input: index; combine: a; cut: of */
    size_t b;       /* combine: b */
    int64_t ma;     /* combine: ma; cut: g */
    int64_t mb;     /* combine: mb */
} gdp_step_t;

typedef enum gdp_e_op {
    GDP_E_VAR = 0,
    GDP_E_CONST,
    GDP_E_ADD,
    GDP_E_SUB,
    GDP_E_MUL,
    GDP_E_PROD,
    GDP_E_MIN,
    GDP_E_MAX,
    GDP_E_IF,
    GDP_E_GET,
    GDP_E_TUP,
    GDP_E_PROJ
} gdp_e_op_t;

typedef enum gdp_c_op {
    GDP_C_LT = 0,
    GDP_C_LE,
    GDP_C_EQ,
    GDP_C_AND,
    GDP_C_OR,
    GDP_C_NOT,
    GDP_C_FLAG,
    GDP_C_ALL
} gdp_c_op_t;

typedef struct gdp_e gdp_e_t;
typedef struct gdp_c gdp_c_t;

struct gdp_e {
    gdp_e_op_t op;
    const char *name; /* var name or map name */
    uint64_t val;     /* const value or mul k */
    const gdp_e_t *a;
    const gdp_e_t *b;
    const gdp_c_t *cond;
};

struct gdp_c {
    gdp_c_op_t op;
    const char *name;      /* flag name or all key */
    const char **keys;     /* all extra keys */
    size_t n_keys;
    const gdp_e_t *a;
    const gdp_e_t *b;
    const gdp_c_t *x;      /* not child or all body */
    const gdp_c_t *const *xs; /* and/or children */
    size_t n_xs;
    const gdp_e_t *witness;
};

typedef struct gdp_goal {
    const char *name;
    const gdp_c_t *const *hyps;
    size_t n_hyps;
} gdp_goal_t;

typedef struct gdp_prod_pair {
    size_t a;
    size_t b;
} gdp_prod_pair_t;

typedef struct gdp_tree gdp_tree_t;
struct gdp_tree {
    bool is_split;
    /* Split node */
    gdp_lin_t split;
    const gdp_tree_t *yes;
    const gdp_tree_t *no;
    /* Leaf node */
    const gdp_step_t *leaf;
    size_t n_leaf;
    const gdp_prod_pair_t *products;
    size_t n_products;
    const gdp_lin_t *squares;
    size_t n_squares;
};

/* =========================================================================
 * Interchange v1.2 DagCert IR
 * ========================================================================= */

typedef struct gdp_dag_lit {
    gdp_lin_t lin;
    bool holds;
} gdp_dag_lit_t;

typedef enum gdp_dag_node_kind {
    GDP_DAG_LEAF = 0,
    GDP_DAG_RES
} gdp_dag_node_kind_t;

typedef struct gdp_dag_node {
    gdp_dag_node_kind_t kind;
    /* Leaf */
    const gdp_dag_lit_t *lits;
    size_t n_lits;
    const gdp_step_t *leaf;
    size_t n_leaf;
    const gdp_prod_pair_t *products;
    size_t n_products;
    const gdp_lin_t *squares;
    size_t n_squares;
    /* Res */
    size_t yes;
    size_t no;
    gdp_lin_t pivot;
} gdp_dag_node_t;

typedef struct gdp_dag_cert {
    const gdp_dag_node_t *nodes;
    size_t n_nodes;
} gdp_dag_cert_t;

/* =========================================================================
 * Rational QGoal IR
 * ========================================================================= */

typedef struct gdp_rat {
    gdp_bigint_t num;
    gdp_bigint_t den;
} gdp_rat_t;

typedef enum gdp_qe_op {
    GDP_QE_VAR = 0,
    GDP_QE_CONST,
    GDP_QE_ADD,
    GDP_QE_SUB,
    GDP_QE_MUL,
    GDP_QE_MIN,
    GDP_QE_MAX,
    GDP_QE_IF
} gdp_qe_op_t;

typedef enum gdp_qc_op {
    GDP_QC_LT = 0,
    GDP_QC_LE,
    GDP_QC_EQ,
    GDP_QC_AND,
    GDP_QC_OR,
    GDP_QC_NOT
} gdp_qc_op_t;

typedef struct gdp_qe gdp_qe_t;
typedef struct gdp_qc gdp_qc_t;

struct gdp_qe {
    gdp_qe_op_t op;
    const char *name;
    gdp_rat_t q;
    const gdp_qe_t *a;
    const gdp_qe_t *b;
    const gdp_qc_t *cond;
};

struct gdp_qc {
    gdp_qc_op_t op;
    const gdp_qe_t *a;
    const gdp_qe_t *b;
    const gdp_qc_t *ca;
    const gdp_qc_t *cb;
};

typedef struct gdp_qgoal {
    const char *name;
    const gdp_qc_t *const *hyps;
    size_t n_hyps;
} gdp_qgoal_t;

/* =========================================================================
 * SosLeaf Quadratic SOS / S-Procedure IR
 * ========================================================================= */

typedef struct gdp_affine_term {
    size_t var_idx;
    gdp_bigint_t coef;
} gdp_affine_term_t;

typedef struct gdp_affine_form {
    const gdp_affine_term_t *coefs;
    size_t n_coefs;
    gdp_bigint_t constant;
} gdp_affine_form_t;

typedef struct gdp_quad_term {
    size_t i;
    size_t j;
    gdp_bigint_t coef;
} gdp_quad_term_t;

typedef struct gdp_quad_poly {
    const gdp_quad_term_t *quad;
    size_t n_quad;
    const gdp_affine_term_t *lin;
    size_t n_lin;
    gdp_bigint_t constant;
} gdp_quad_poly_t;

typedef struct gdp_sos_term {
    gdp_bigint_t weight;
    gdp_affine_form_t form;
} gdp_sos_term_t;

typedef struct gdp_sos_cert {
    gdp_bigint_t scale;
    const gdp_sos_term_t *terms;
    size_t n_terms;
} gdp_sos_cert_t;

typedef struct gdp_quad_implies_cert {
    gdp_bigint_t scale;
    const gdp_bigint_t *mults;
    size_t n_mults;
    const gdp_sos_term_t *sos;
    size_t n_sos;
} gdp_quad_implies_cert_t;

typedef struct gdp_sos_leaf_data {
    bool has_rows;
    const size_t *rows;
    size_t n_rows;
    const gdp_prod_pair_t *row_prods;
    size_t n_row_prods;
    const char *const *var_order;
    size_t n_vars;
    gdp_quad_implies_cert_t cert;
} gdp_sos_leaf_data_t;

typedef enum gdp_sos_tree_kind {
    GDP_SOS_TREE_LEAF = 0,
    GDP_SOS_TREE_LEAF_SOS,
    GDP_SOS_TREE_SPLIT
} gdp_sos_tree_kind_t;

typedef struct gdp_sos_tree gdp_sos_tree_t;
struct gdp_sos_tree {
    gdp_sos_tree_kind_t kind;
    /* Split */
    gdp_lin_t split;
    const gdp_sos_tree_t *yes;
    const gdp_sos_tree_t *no;
    /* Standard Leaf */
    const gdp_step_t *leaf;
    size_t n_leaf;
    const gdp_prod_pair_t *products;
    size_t n_products;
    const gdp_lin_t *squares;
    size_t n_squares;
    /* SOS Leaf */
    gdp_sos_leaf_data_t leaf_sos;
};

/* =========================================================================
 * Propositional RUP / DRAT + SAT Model Checker IR
 * ========================================================================= */

typedef struct gdp_rup_clause {
    const int32_t *lits;
    size_t len;
} gdp_rup_clause_t;

typedef enum gdp_rup_step_kind {
    GDP_RUP_ADD = 0,
    GDP_RUP_DELETE
} gdp_rup_step_kind_t;

typedef struct gdp_rup_step {
    gdp_rup_step_kind_t kind;
    gdp_rup_clause_t clause;
} gdp_rup_step_t;

typedef struct gdp_rup_proof {
    const gdp_rup_step_t *steps;
    size_t n_steps;
} gdp_rup_proof_t;

/* =========================================================================
 * Trusted Kernel Checker Entry Points (Zero Solver Trust)
 * ========================================================================= */

/* Compare two UTF-8 strings by UTF-16 code units (matches JS / Lean / Rust). */
int gdp_cmp_utf16(const char *a, const char *b);

/* Linear & cutting-plane derivation and witness checkers */
bool gdp_check_refutation(const gdp_constraint_t *constraints, size_t n_constraints,
                          const gdp_step_t *steps, size_t n_steps, bool integral);
bool gdp_check_witness(const gdp_constraint_t *constraints, size_t n_constraints,
                       const char *const *var_names, const int64_t *var_vals, size_t n_vars);

/* Split-tree, DAG v1.2, and Rational QGoal checkers */
bool gdp_check_goal(const gdp_goal_t *goal, const gdp_tree_t *tree);
bool gdp_check_dag_goal(const gdp_goal_t *goal, const gdp_dag_cert_t *cert);
bool gdp_check_q_goal(const gdp_qgoal_t *goal, const gdp_tree_t *tree);

/* SOS / S-procedure quadratic checkers */
bool gdp_check_sos(const gdp_quad_poly_t *p, const gdp_sos_cert_t *cert);
bool gdp_check_quad_implies(const gdp_quad_poly_t *hyps, size_t n_hyps,
                            const gdp_quad_poly_t *goal, const gdp_quad_implies_cert_t *cert);
bool gdp_check_sos_refute(const gdp_quad_poly_t *hyps, size_t n_hyps,
                          const gdp_quad_implies_cert_t *cert);
bool gdp_check_sos_tree(const gdp_goal_t *goal, const gdp_sos_tree_t *tree);

/* RUP / DRAT & SAT model checkers */
bool gdp_check_rup(const gdp_rup_clause_t *cnf, size_t n_cnf, const gdp_rup_proof_t *proof);
bool gdp_check_sat_model(const gdp_rup_clause_t *cnf, size_t n_cnf,
                         const bool *model, size_t model_len);

/* =========================================================================
 * Interchange v1.0 / v1.1 / v1.2 Document Checker (with same_json guard)
 * ========================================================================= */

typedef struct gdp_claim {
    const char *name;
    bool accepted;
    const char *why; /* NULL when accepted */
} gdp_claim_t;

typedef struct gdp_report {
    const char *kind;      /* NULL when malformed */
    const char *version;   /* NULL when malformed */
    gdp_claim_t *claims;
    size_t n_claims;
    const char *malformed; /* NULL when well-formed */
    bool accepted;
    char sha256[65];       /* SHA-256 of input document bytes */
} gdp_report_t;

const char *gdp_decided_by(const char *kind);
bool gdp_check_interchange_json(const char *json_bytes, size_t json_len,
                                gdp_arena_t *arena, gdp_report_t *out_report);

/* =========================================================================
 * Zero-Cost C23 Runtime Primitives: Sealed Proof Tokens & Policy Shield
 * ========================================================================= */

#define GDP_PROOF_MAGIC ((uint64_t)0x47445050524F4F46ULL) /* "GDPPROOF" */

typedef struct gdp_proof {
    uint64_t _seal; /* Internal kernel-verified seal tag; forged zero/arbitrary tokens fail closed */
    uint32_t goal_count;
    bool proven;
    bool checked;
    char kind[32];
    char sha256[65];
} gdp_proof_t;

bool gdp_proof_is_valid(const gdp_proof_t *proof);
bool gdp_seal_interchange_proof(const char *json_bytes, size_t json_len, gdp_proof_t *out_proof);
bool gdp_seal_goal_proof(const gdp_goal_t *goal, const gdp_tree_t *tree, gdp_proof_t *out_proof);
bool gdp_seal_dag_proof(const gdp_goal_t *goal, const gdp_dag_cert_t *cert, gdp_proof_t *out_proof);
bool gdp_seal_sos_proof(const gdp_quad_poly_t *p, const gdp_sos_cert_t *cert, gdp_proof_t *out_proof);
bool gdp_seal_rup_proof(const gdp_rup_clause_t *cnf, size_t n_cnf,
                        const gdp_rup_proof_t *rup, gdp_proof_t *out_proof);

typedef enum gdp_shield_status {
    GDP_SHIELD_OK = 0,
    GDP_SHIELD_ERR_UNPROVEN,
    GDP_SHIELD_ERR_DENIED,
    GDP_SHIELD_ERR_ASSUME_FAILED,
    GDP_SHIELD_ERR_ACTION_FAILED,
    GDP_SHIELD_ERR_INVALID_ARG
} gdp_shield_status_t;

typedef bool (*gdp_shield_allow_fn)(const void *params, const void *state, const void *input);
typedef bool (*gdp_shield_flag_fn)(const void *params, const void *state, const void *input,
                                   uint32_t flag_id);
typedef bool (*gdp_shield_step_fn)(const void *params, void *state, const void *input);
typedef int (*gdp_shield_action_fn)(void *ctx);
typedef void (*gdp_shield_audit_fn)(uint64_t step, uint32_t flag_id, bool granted,
                                    const void *state, void *audit_ctx);

typedef struct gdp_policy_shield {
    gdp_proof_t proof;
    const void *params;
    void *state;
    gdp_shield_allow_fn allow_fn;
    gdp_shield_flag_fn flag_fn;
    gdp_shield_step_fn step_fn;
    gdp_shield_audit_fn audit_fn;
    void *audit_ctx;
    uint64_t step_count;
    bool initialized;
} gdp_policy_shield_t;

gdp_shield_status_t gdp_shield_init(gdp_policy_shield_t *shield,
                                    const gdp_proof_t *proof,
                                    const void *params,
                                    void *state,
                                    gdp_shield_allow_fn allow_fn,
                                    gdp_shield_flag_fn flag_fn,
                                    gdp_shield_step_fn step_fn);
void gdp_shield_set_audit(gdp_policy_shield_t *shield, gdp_shield_audit_fn fn, void *ctx);
bool gdp_shield_check(const gdp_policy_shield_t *shield, uint32_t flag_id, const void *input);
gdp_shield_status_t gdp_shield_enforce(gdp_policy_shield_t *shield,
                                       uint32_t flag_id,
                                       const void *input,
                                       gdp_shield_action_fn action,
                                       void *action_ctx,
                                       int *out_action_rc);
uint64_t gdp_shield_step_count(const gdp_policy_shield_t *shield);

#ifndef __cplusplus
/* C23 _Generic guard/gate helpers */
static inline bool gdp_gate_proof(const gdp_proof_t *p) { return gdp_proof_is_valid(p); }
static inline bool gdp_gate_shield(const gdp_policy_shield_t *s) {
    return s && s->initialized && gdp_proof_is_valid(&s->proof);
}
static inline bool gdp_gate_report(const gdp_report_t *r) { return r && r->accepted && !r->malformed; }

#define gdp_gate_ready(obj)              \
    _Generic((obj),                      \
        gdp_proof_t *: gdp_gate_proof,   \
        const gdp_proof_t *: gdp_gate_proof, \
        gdp_policy_shield_t *: gdp_gate_shield, \
        const gdp_policy_shield_t *: gdp_gate_shield, \
        gdp_report_t *: gdp_gate_report, \
        const gdp_report_t *: gdp_gate_report \
    )(obj)
#endif

/* =========================================================================
 * Clean C23 Rule Builder API (Arena-Backed)
 * ========================================================================= */

typedef struct gdp_rb_kv_e {
    const char *name;
    const gdp_e_t *expr;
} gdp_rb_kv_e_t;

typedef struct gdp_rb_kv_c {
    const char *name;
    const gdp_c_t *cond;
} gdp_rb_kv_c_t;

typedef struct gdp_rb_step_law {
    const char *name;
    const gdp_c_t *when_cond; /* optional trigger condition (NULL if unconditional) */
    const gdp_c_t *then_cond; /* post-step obligation (may use gdp_e_next / "x'") */
    size_t steps;             /* 0 or 1 = single-step; k > 1 = k-step law */
} gdp_rb_step_law_t;

typedef enum gdp_fn_kind {
    GDP_FN_DIV = 0,
    GDP_FN_MOD,
    GDP_FN_CONST
} gdp_fn_kind_t;

typedef struct gdp_rb_fn {
    const char *name;
    uint64_t arg; /* divisor for div/mod, value for const */
    gdp_fn_kind_t kind;
    uint32_t _pad;
} gdp_rb_fn_t;

typedef struct gdp_rb_map {
    const char *name;
    uint64_t default_val;
} gdp_rb_map_t;

typedef struct gdp_rb_map_step {
    const char *map_name;
    const char *each_var; /* non-NULL => MapUpdate::Each, NULL => MapUpdate::Point */
    const gdp_e_t *key;   /* used when each_var == NULL */
    const gdp_e_t *value;
} gdp_rb_map_step_t;

typedef struct gdp_rb_sum {
    const char *name;
    const char *key_var;
    const gdp_e_t *term;
    const gdp_c_t *reset; /* optional reset condition (NULL if none) */
} gdp_rb_sum_t;

typedef struct gdp_rb_count {
    const char *name;
    const char *j_var;
    const char *key_var;
    const char *lo_var; /* optional lower-bound variable (NULL if none) */
    const gdp_e_t *below;
    const gdp_e_t *body;
    uint64_t base_val;
    uint32_t has_base;
    uint32_t _pad;
} gdp_rb_count_t;

typedef struct gdp_rule_builder {
    gdp_arena_t *arena;
    const char *name;
    const char **params;
    size_t n_params, cap_params;
    const char **inputs;
    size_t n_inputs, cap_inputs;
    gdp_rb_kv_e_t *init_state;
    size_t n_init_state, cap_init_state;
    gdp_rb_kv_c_t *flags;
    size_t n_flags, cap_flags;
    gdp_rb_kv_e_t *step_state;
    size_t n_step_state, cap_step_state;
    const gdp_c_t *pre;
    const gdp_c_t *assume;
    gdp_rb_kv_c_t *laws;
    size_t n_laws, cap_laws;
    /* Strictly additive extensions (all 8-byte aligned, zero padding) */
    gdp_rb_step_law_t *step_laws;
    size_t n_step_laws, cap_step_laws;
    gdp_rb_fn_t *fns;
    size_t n_fns, cap_fns;
    gdp_rb_map_t *maps;
    size_t n_maps, cap_maps;
    const char **input_maps;
    size_t n_input_maps, cap_input_maps;
    gdp_rb_map_step_t *step_maps;
    size_t n_step_maps, cap_step_maps;
    gdp_rb_sum_t *sums;
    size_t n_sums, cap_sums;
    gdp_rb_count_t *counts;
    size_t n_counts, cap_counts;
} gdp_rule_builder_t;

typedef struct gdp_fun_builder {
    gdp_rule_builder_t rb;
} gdp_fun_builder_t;

void gdp_rb_init(gdp_rule_builder_t *rb, gdp_arena_t *arena, const char *name);
bool gdp_rb_add_param(gdp_rule_builder_t *rb, const char *name);
bool gdp_rb_add_input(gdp_rule_builder_t *rb, const char *name);
bool gdp_rb_add_state(gdp_rule_builder_t *rb, const char *name, const gdp_e_t *init_expr,
                      const gdp_e_t *step_expr);
bool gdp_rb_add_flag(gdp_rule_builder_t *rb, const char *name, const gdp_c_t *cond);
void gdp_rb_set_pre(gdp_rule_builder_t *rb, const gdp_c_t *pre);
void gdp_rb_set_assume(gdp_rule_builder_t *rb, const gdp_c_t *assume);
bool gdp_rb_conjoin_pre(gdp_rule_builder_t *rb, const gdp_c_t *cond);
bool gdp_rb_conjoin_assume(gdp_rule_builder_t *rb, const gdp_c_t *cond);
bool gdp_rb_add_law(gdp_rule_builder_t *rb, const char *name, const gdp_c_t *holds);
bool gdp_rb_add_step_law(gdp_rule_builder_t *rb, const char *name, const gdp_c_t *then_cond);
bool gdp_rb_add_step_law_when(gdp_rule_builder_t *rb, const char *name,
                              const gdp_c_t *when_cond, const gdp_c_t *then_cond,
                              size_t steps);

/* Bounded & typed domain helpers (C23 parity with UpTo<N>, Bool, GdpChoice, Option<Nat>) */
bool gdp_rb_add_upto_param(gdp_rule_builder_t *rb, const char *name, uint64_t max_val);
bool gdp_rb_add_upto_input(gdp_rule_builder_t *rb, const char *name, uint64_t max_val);
bool gdp_rb_add_bool_param(gdp_rule_builder_t *rb, const char *name);
bool gdp_rb_add_bool_input(gdp_rule_builder_t *rb, const char *name);
bool gdp_rb_add_choice_param(gdp_rule_builder_t *rb, const char *name, uint64_t n_variants);
bool gdp_rb_add_choice_input(gdp_rule_builder_t *rb, const char *name, uint64_t n_variants);
bool gdp_rb_add_option_param(gdp_rule_builder_t *rb, const char *name);
bool gdp_rb_add_option_input(gdp_rule_builder_t *rb, const char *name);

/* DirectFn helpers: integer floor division, modulo, and constant functions */
const gdp_e_t *gdp_rb_div(gdp_rule_builder_t *rb, const gdp_e_t *expr, uint64_t divisor);
const gdp_e_t *gdp_rb_mod(gdp_rule_builder_t *rb, const gdp_e_t *expr, uint64_t divisor);
const gdp_e_t *gdp_rb_const_fn(gdp_rule_builder_t *rb, const char *name, uint64_t value,
                               const gdp_e_t *arg);

/* Stateful maps, input maps, sums, and counted aggregates */
bool gdp_rb_add_map(gdp_rule_builder_t *rb, const char *name, uint64_t default_val);
bool gdp_rb_set_map_step_point(gdp_rule_builder_t *rb, const char *map_name,
                               const gdp_e_t *key, const gdp_e_t *value);
bool gdp_rb_set_map_step_each(gdp_rule_builder_t *rb, const char *map_name,
                              const char *each_var, const gdp_e_t *value);
bool gdp_rb_add_input_map(gdp_rule_builder_t *rb, const char *name);
bool gdp_rb_add_sum(gdp_rule_builder_t *rb, const char *name, const char *key_var,
                    const gdp_e_t *term, const gdp_c_t *reset_cond);
bool gdp_rb_add_map_sum(gdp_rule_builder_t *rb, const char *name, const char *map_name);
bool gdp_rb_add_count(gdp_rule_builder_t *rb, const char *name, const char *j_var,
                      const char *key_var, const gdp_e_t *below, const gdp_e_t *body,
                      const char *lo_var, bool has_base, uint64_t base_val);

/* Stateless function / decision builder (C23 parity with Rust `gdp_fun!` / `prove_decision`) */
void gdp_fb_init(gdp_fun_builder_t *fb, gdp_arena_t *arena, const char *name);
bool gdp_fb_add_param(gdp_fun_builder_t *fb, const char *name);
bool gdp_fb_add_upto_param(gdp_fun_builder_t *fb, const char *name, uint64_t max_val);
bool gdp_fb_add_bool_param(gdp_fun_builder_t *fb, const char *name);
bool gdp_fb_add_choice_param(gdp_fun_builder_t *fb, const char *name, uint64_t n_variants);
bool gdp_fb_add_option_param(gdp_fun_builder_t *fb, const char *name);
bool gdp_fb_add_input(gdp_fun_builder_t *fb, const char *name);
bool gdp_fb_add_upto_input(gdp_fun_builder_t *fb, const char *name, uint64_t max_val);
bool gdp_fb_add_bool_input(gdp_fun_builder_t *fb, const char *name);
bool gdp_fb_add_choice_input(gdp_fun_builder_t *fb, const char *name, uint64_t n_variants);
bool gdp_fb_add_option_input(gdp_fun_builder_t *fb, const char *name);
bool gdp_fb_add_return(gdp_fun_builder_t *fb, const char *name, const gdp_e_t *expr);
bool gdp_fb_add_flag(gdp_fun_builder_t *fb, const char *name, const gdp_c_t *cond);
const gdp_e_t *gdp_fb_div(gdp_fun_builder_t *fb, const gdp_e_t *expr, uint64_t divisor);
const gdp_e_t *gdp_fb_mod(gdp_fun_builder_t *fb, const gdp_e_t *expr, uint64_t divisor);
bool gdp_fb_conjoin_pre(gdp_fun_builder_t *fb, const gdp_c_t *cond);
bool gdp_fb_conjoin_assume(gdp_fun_builder_t *fb, const gdp_c_t *cond);
bool gdp_fb_add_law(gdp_fun_builder_t *fb, const char *name, const gdp_c_t *holds);

/* Expression & condition constructors */
const gdp_e_t *gdp_e_var(gdp_arena_t *a, const char *name);
const gdp_e_t *gdp_e_const(gdp_arena_t *a, uint64_t val);
const gdp_e_t *gdp_e_add(gdp_arena_t *a, const gdp_e_t *lhs, const gdp_e_t *rhs);
const gdp_e_t *gdp_e_sub(gdp_arena_t *a, const gdp_e_t *lhs, const gdp_e_t *rhs);
const gdp_e_t *gdp_e_mul(gdp_arena_t *a, uint64_t k, const gdp_e_t *expr);
const gdp_e_t *gdp_e_prod(gdp_arena_t *a, const gdp_e_t *lhs, const gdp_e_t *rhs);
const gdp_e_t *gdp_e_min(gdp_arena_t *a, const gdp_e_t *lhs, const gdp_e_t *rhs);
const gdp_e_t *gdp_e_max(gdp_arena_t *a, const gdp_e_t *lhs, const gdp_e_t *rhs);
const gdp_e_t *gdp_e_if(gdp_arena_t *a, const gdp_c_t *cond, const gdp_e_t *then_e,
                        const gdp_e_t *else_e);
const gdp_e_t *gdp_e_get(gdp_arena_t *a, const char *map, const gdp_e_t *key);
const gdp_e_t *gdp_e_tup(gdp_arena_t *a, const gdp_e_t *lhs, const gdp_e_t *rhs);
const gdp_e_t *gdp_e_proj(gdp_arena_t *a, uint8_t k, const gdp_e_t *expr);
/* Primed post-step expression helper for StepLaw obligations (e.g. used -> used') */
const gdp_e_t *gdp_e_next(gdp_arena_t *a, const gdp_e_t *expr);

const gdp_c_t *gdp_c_lt(gdp_arena_t *a, const gdp_e_t *lhs, const gdp_e_t *rhs);
const gdp_c_t *gdp_c_le(gdp_arena_t *a, const gdp_e_t *lhs, const gdp_e_t *rhs);
const gdp_c_t *gdp_c_eq(gdp_arena_t *a, const gdp_e_t *lhs, const gdp_e_t *rhs);
const gdp_c_t *gdp_c_gt(gdp_arena_t *a, const gdp_e_t *lhs, const gdp_e_t *rhs);
const gdp_c_t *gdp_c_ge(gdp_arena_t *a, const gdp_e_t *lhs, const gdp_e_t *rhs);
const gdp_c_t *gdp_c_ne(gdp_arena_t *a, const gdp_e_t *lhs, const gdp_e_t *rhs);
const gdp_c_t *gdp_c_not(gdp_arena_t *a, const gdp_c_t *x);
const gdp_c_t *gdp_c_flag(gdp_arena_t *a, const char *name);
const gdp_c_t *gdp_c_and(gdp_arena_t *a, const gdp_c_t *const *xs, size_t n);
const gdp_c_t *gdp_c_or(gdp_arena_t *a, const gdp_c_t *const *xs, size_t n);
const gdp_c_t *gdp_c_implies(gdp_arena_t *a, const gdp_c_t *lhs, const gdp_c_t *rhs);
const gdp_c_t *gdp_c_iff(gdp_arena_t *a, const gdp_c_t *lhs, const gdp_c_t *rhs);
const gdp_c_t *gdp_c_in_range(gdp_arena_t *a, const gdp_e_t *expr, uint64_t lo, uint64_t hi);
const gdp_c_t *gdp_c_is_choice(gdp_arena_t *a, const char *var_name, uint64_t variant_idx);
const gdp_c_t *gdp_c_is_some(gdp_arena_t *a, const char *var_name);
const gdp_c_t *gdp_c_is_none(gdp_arena_t *a, const char *var_name);
const gdp_c_t *gdp_c_true(gdp_arena_t *a);
const gdp_c_t *gdp_c_false(gdp_arena_t *a);
/* Parse a serialized IR condition JSON (e.g. guard_json from synthesize_guard) into gdp_c_t */
const gdp_c_t *gdp_c_from_json(gdp_arena_t *a, const char *json, size_t len,
                               char *err_buf, size_t err_cap);

/* Serialize rule builder to a JSON prove_laws RPC request payload (arena-allocated). */
char *gdp_rb_to_prove_laws_json(const gdp_rule_builder_t *rb, size_t *out_len);

/* =========================================================================
 * Optional Zero-Transport-Trust FFI Bridge (c/src/gdp_wired_ffi_bridge.c)
 * ========================================================================= */

typedef enum gdp_bridge_mode {
    GDP_BRIDGE_MODE_STATIC_CLI = 0, /* Pure static production mode: spawns CLI prover, no dlopen */
    GDP_BRIDGE_MODE_DLOPEN = 1      /* Optional dev/test mode: dlopen(libgdp_wired_ffi.{so,dylib}) */
} gdp_bridge_mode_t;

typedef struct gdp_bridge gdp_bridge_t;

gdp_bridge_t *gdp_bridge_open_dlopen(const char *lib_path, char *err_buf, size_t err_cap);
gdp_bridge_t *gdp_bridge_open_cli(const char *cli_path, char *err_buf, size_t err_cap);
void gdp_bridge_close(gdp_bridge_t *bridge);
gdp_bridge_mode_t gdp_bridge_mode(const gdp_bridge_t *bridge);

/*
 * Raw untrusted RPC call (caller frees returned buffer via free()).
 * WARNING: Output from the FFI bridge is UNTRUSTED until verified by gdp_wired_kernel.c!
 */
char *gdp_bridge_raw_call(gdp_bridge_t *bridge, const char *req_json, size_t req_len,
                          size_t *out_len, char *err_buf, size_t err_cap);

/*
 * Zero-transport-trust prove & verify: sends `prove_laws` over FFI/CLI, extracts the returned
 * Interchange certificate, and ALWAYS re-verifies it inside the pure-C23 trusted kernel before
 * sealing `out_proof`. Refuses any unverified or tampered response!
 */
bool gdp_bridge_prove_and_verify_rule(gdp_bridge_t *bridge, const gdp_rule_builder_t *rb,
                                      gdp_proof_t *out_proof, char *err_buf, size_t err_cap);

/*
 * Zero-transport-trust document verification: checks directly in `gdp_wired_kernel.c` for
 * `goals`/`dagGoals`/`qgoals`/`laws`, or asks bridge for `goals_of` on higher-level kinds
 * (`stepLaws`/`kInduction`/`liveness`/etc.) and ALWAYS re-verifies locally before sealing!
 */
bool gdp_bridge_verify_document(gdp_bridge_t *bridge, const char *doc_json, size_t doc_len,
                                gdp_proof_t *out_proof, char *err_buf, size_t err_cap);

/* -------------------------------------------------------------------------
 * Full Stateful-Rule Workflow SDK (All structs ordered largest-align-first)
 * ------------------------------------------------------------------------- */

/* Multi-rule conflict & mutual-violation detection */
typedef struct gdp_rb_binding {
    const char *local_var;
    const char *shared_var;
} gdp_rb_binding_t;

typedef struct gdp_rule_entry {
    const char *name;
    const gdp_rule_builder_t *rule;
    const gdp_rb_binding_t *bindings;
    size_t n_bindings;
} gdp_rule_entry_t;

typedef struct gdp_conflict_item {
    const char *kind;         /* "schema" | "satisfiability" | "interference" | "decision" | "dead_transition" */
    const char *rule_a;
    const char *rule_b;
    const char *summary;
    const char *witness_json; /* NULL if no concrete witness */
} gdp_conflict_item_t;

typedef struct gdp_conflict_report {
    gdp_conflict_item_t *conflicts;
    size_t n_conflicts;
    const char *raw_json;
    bool ok;
    bool conflict_free;
    bool proven_conflict_free;
    bool checked;
} gdp_conflict_report_t;

bool gdp_bridge_check_conflicts(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                const gdp_rule_entry_t *entries, size_t n_entries,
                                const char *const *compare_flags, size_t n_compare_flags,
                                gdp_conflict_report_t *out_report,
                                char *err_buf, size_t err_cap);

/* Detailed proving, refutation traces, counterexample search & invariant inference */
typedef enum gdp_verdict_kind {
    GDP_VERDICT_PROVEN = 0,
    GDP_VERDICT_REFUTED,
    GDP_VERDICT_UNKNOWN,
    GDP_VERDICT_ERROR
} gdp_verdict_kind_t;

typedef struct gdp_prove_result {
    gdp_proof_t proof;               /* ONLY valid/sealed when verdict == GDP_VERDICT_PROVEN AND kernel-verified! */
    const char *failing_goal;
    const char *why;
    const char *witness_json;
    const char *counterexample_json; /* minimal trace from search_counterexample when refuted */
    size_t n_inferred_laws;
    const char *raw_json;
    gdp_verdict_kind_t verdict;
} gdp_prove_result_t;

bool gdp_bridge_prove_rule_detailed(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                    const gdp_rule_builder_t *rb, bool allow_infer,
                                    uint64_t budget, gdp_prove_result_t *out_res,
                                    char *err_buf, size_t err_cap);

bool gdp_bridge_search_counterexample(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                      const gdp_rule_builder_t *rb, size_t law_index,
                                      size_t max_steps, size_t max_runs, bool minimize,
                                      bool *out_found, const char **out_cex_json,
                                      char *err_buf, size_t err_cap);

bool gdp_bridge_infer_laws(gdp_bridge_t *bridge, gdp_arena_t *arena,
                           const gdp_rule_builder_t *rb, uint64_t budget,
                           gdp_prove_result_t *out_res,
                           const char ***out_inferred_texts, size_t *out_n_inferred,
                           char *err_buf, size_t err_cap);

/* Guard synthesis & rule hygiene auditing */
typedef struct gdp_synth_guard_result {
    const char *guard_source;
    const char *guard_json;
    const char *repaired_machine_json;
    const char *tight_witness_json;
    const char *why;
    const char *raw_json;
    bool proven;
    bool checked;
    bool weakest;
} gdp_synth_guard_result_t;

bool gdp_bridge_synthesize_guard(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                 const gdp_rule_builder_t *rb, const char *flag_name,
                                 const char *const *reads, size_t n_reads,
                                 bool check_weakest, uint64_t budget,
                                 gdp_synth_guard_result_t *out_res,
                                 char *err_buf, size_t err_cap);

typedef struct gdp_shadowed_arm {
    const char *state_field;
    size_t depth;
    bool proven_unreachable;
} gdp_shadowed_arm_t;

typedef struct gdp_audit_report {
    const char **dead_flags;
    size_t n_dead_flags;
    const char **always_true_flags;
    size_t n_always_true_flags;
    const char **vacuous_step_laws;
    size_t n_vacuous_step_laws;
    gdp_shadowed_arm_t *shadowed_arms;
    size_t n_shadowed_arms;
    const char *summary;
    const char *raw_json;
    bool clean;
    bool pre_unsatisfiable;
    bool assume_unsatisfiable;
} gdp_audit_report_t;

bool gdp_bridge_audit_rule(gdp_bridge_t *bridge, gdp_arena_t *arena,
                           const gdp_rule_builder_t *rb, uint64_t budget,
                           gdp_audit_report_t *out_report,
                           char *err_buf, size_t err_cap);

/* Semantic diff & live-state migration proving */
typedef enum gdp_diff_kind {
    GDP_DIFF_EQUIVALENT = 0,
    GDP_DIFF_STRICTLY_TIGHTER,
    GDP_DIFF_STRICTLY_LOOSER,
    GDP_DIFF_INCOMPARABLE,
    GDP_DIFF_UNKNOWN
} gdp_diff_kind_t;

typedef struct gdp_delta_check {
    const char *witness_json;
    bool possible;
    bool proven;
    bool checked;
} gdp_delta_check_t;

typedef struct gdp_diff_result {
    gdp_delta_check_t newly_allowed;
    gdp_delta_check_t newly_denied;
    const char *classification_str;
    const char *raw_json;
    gdp_diff_kind_t classification;
} gdp_diff_result_t;

bool gdp_bridge_diff_rules(gdp_bridge_t *bridge, gdp_arena_t *arena,
                           const gdp_rule_builder_t *old_rb,
                           const gdp_rule_builder_t *new_rb,
                           const char *compare_flag_old,
                           const char *compare_flag_new,
                           const gdp_rb_kv_e_t *state_map, size_t n_state_map,
                           uint64_t budget,
                           gdp_diff_result_t *out_res,
                           char *err_buf, size_t err_cap);

typedef struct gdp_migration_result {
    const char *why;
    const char *witness_json;
    const char *raw_json;
    bool proven;
    bool checked;
    bool v1_ok;
    bool transfer_ok;
    bool v2_from_any_ok;
} gdp_migration_result_t;

bool gdp_bridge_prove_migration(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                const gdp_rule_builder_t *v1_rb,
                                const gdp_rule_builder_t *v2_rb,
                                const gdp_rb_kv_e_t *migrate_map, size_t n_migrate,
                                const gdp_c_t *preserves_cond,
                                uint64_t budget,
                                gdp_migration_result_t *out_res,
                                char *err_buf, size_t err_cap);

/* Step laws, k-induction, liveness, extremal linear bounds & 64-bit BV safety */
bool gdp_bridge_prove_step_laws(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                const gdp_rule_builder_t *rb, uint64_t budget,
                                gdp_prove_result_t *out_res,
                                char *err_buf, size_t err_cap);

bool gdp_bridge_prove_k_induction(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                  const gdp_rule_builder_t *rb,
                                  size_t target_law_index, size_t max_k,
                                  size_t *out_used_k, uint64_t budget,
                                  gdp_prove_result_t *out_res,
                                  char *err_buf, size_t err_cap);

typedef enum gdp_fairness {
    GDP_FAIRNESS_NONE = 0,
    GDP_FAIRNESS_WEAK,
    GDP_FAIRNESS_STRONG
} gdp_fairness_t;

typedef struct gdp_liveness_helpful {
    const gdp_c_t *when_cond;    /* optional trigger (NULL if unconditional) */
    const gdp_rb_kv_e_t *request;
    size_t n_request;
} gdp_liveness_helpful_t;

typedef struct gdp_liveness_spec {
    const char *name;
    const gdp_c_t *from;
    const gdp_c_t *to;
    const gdp_e_t *const *rank;  /* 1+ lexicographic ranking expressions */
    size_t n_rank;
    const gdp_rb_kv_e_t *request;
    size_t n_request;
    const gdp_liveness_helpful_t *helpful;
    size_t n_helpful;
    gdp_fairness_t fairness;
} gdp_liveness_spec_t;

bool gdp_bridge_prove_liveness(gdp_bridge_t *bridge, gdp_arena_t *arena,
                               const gdp_rule_builder_t *rb,
                               const gdp_liveness_spec_t *live,
                               uint64_t budget,
                               gdp_prove_result_t *out_res,
                               char *err_buf, size_t err_cap);

typedef enum gdp_bound_dir {
    GDP_BOUND_UPPER = 0,
    GDP_BOUND_LOWER,
    GDP_BOUND_BOTH
} gdp_bound_dir_t;

typedef struct gdp_bound_coef {
    const char *param;
    int64_t coef;
} gdp_bound_coef_t;

typedef struct gdp_extremal_bound {
    const char *text;
    gdp_bound_coef_t *coefs;
    size_t n_coefs;
    int64_t constant;
    const char *tight_witness_json;
    bool present;
    bool proven;
    bool checked;
    bool tight;
} gdp_extremal_bound_t;

typedef struct gdp_bounds_report {
    gdp_extremal_bound_t upper;
    gdp_extremal_bound_t lower;
    const char *raw_json;
} gdp_bounds_report_t;

bool gdp_bridge_bounds_of(gdp_bridge_t *bridge, gdp_arena_t *arena,
                          const gdp_rule_builder_t *rb,
                          const gdp_e_t *target,
                          const char *const *basis_params, size_t n_basis,
                          gdp_bound_dir_t dir, uint64_t budget,
                          gdp_bounds_report_t *out_rep,
                          char *err_buf, size_t err_cap);

typedef struct gdp_bv_result {
    size_t clauses;
    size_t rup_steps;
    const char *reason;
    const char *counterexample_json;
    const char *raw_json;
    gdp_verdict_kind_t verdict;
    bool proven;
    bool checked;
    bool trapped;
} gdp_bv_result_t;

bool gdp_bridge_prove_bv(gdp_bridge_t *bridge, gdp_arena_t *arena,
                         const char *name, const char *bv_cond_json,
                         bool check_traps, uint64_t budget,
                         gdp_bv_result_t *out_res,
                         char *err_buf, size_t err_cap);

/* Stateless function / decision proving (C23 parity with Rust `prove_decision` / `gdp_fun!`) */
bool gdp_bridge_prove_decision(gdp_bridge_t *bridge, gdp_arena_t *arena,
                               const gdp_fun_builder_t *fb, uint64_t budget,
                               gdp_prove_result_t *out_res,
                               char *err_buf, size_t err_cap);

/* Loop termination/invariant proving & structural fold proving (zero-solver-trust) */
typedef struct gdp_loop_spec {
    const char *name;
    const char *const *params;
    size_t n_params;
    const char *const *inputs;
    size_t n_inputs;
    const gdp_rb_kv_e_t *init_state;
    size_t n_init_state;
    const gdp_c_t *while_cond;
    const gdp_rb_kv_e_t *body;
    size_t n_body;
    const gdp_c_t *pre;
    const gdp_c_t *assume;
    const gdp_rb_kv_c_t *laws;
    size_t n_laws;
    const gdp_e_t *const *rank; /* optional: NULL/0 => auto-synthesize ranking function */
    size_t n_rank;
} gdp_loop_spec_t;

bool gdp_bridge_prove_loop(gdp_bridge_t *bridge, gdp_arena_t *arena,
                           const gdp_loop_spec_t *loop_spec, uint64_t budget,
                           gdp_prove_result_t *out_res,
                           char *err_buf, size_t err_cap);

typedef struct gdp_fold_spec {
    const char *name;
    const char *const *params;
    size_t n_params;
    const char *const *inputs;
    size_t n_inputs;
    const gdp_rb_kv_e_t *leaf;
    size_t n_leaf;
    const gdp_rb_kv_e_t *node;
    size_t n_node;
    const gdp_c_t *pre;
    const gdp_c_t *assume;
    const gdp_rb_kv_c_t *laws;
    size_t n_laws;
} gdp_fold_spec_t;

bool gdp_bridge_prove_fold(gdp_bridge_t *bridge, gdp_arena_t *arena,
                           const gdp_fold_spec_t *fold_spec, uint64_t budget,
                           gdp_prove_result_t *out_res,
                           char *err_buf, size_t err_cap);

/* Standalone ISO C23 code generation over FFI (`emit_c`) */
typedef struct gdp_emit_c_opts {
    const char *prefix;   /* optional C identifier prefix override */
    size_t map_capacity;  /* 0 => default (64) */
    bool all_proven;      /* marks all rb->laws proven & checked when true */
    bool allow_unproven;  /* allow emitting when laws are not marked proven */
    uint8_t _pad[6];
} gdp_emit_c_opts_t;

typedef struct gdp_emit_c_result {
    const char *source;
    const char *digest;
    const char *prefix;
    const char *macro_prefix;
    const char *raw_json;
    bool all_proven;
    uint8_t _pad[7];
} gdp_emit_c_result_t;

bool gdp_bridge_emit_c(gdp_bridge_t *bridge, gdp_arena_t *arena,
                       const gdp_rule_builder_t *rb,
                       const gdp_emit_c_opts_t *opts,
                       gdp_emit_c_result_t *out_res,
                       char *err_buf, size_t err_cap);

/* Standalone Lean 4.37.1 proof-replay & statement-pinned handoff emission over FFI */
typedef struct gdp_emit_lean_result {
    const char *source;
    const char *digest;
    const char *module_name;
    const char *raw_json;
    size_t goal_count;
    bool all_proven;
    uint8_t _pad[7];
} gdp_emit_lean_result_t;

typedef struct gdp_lean_handoff_result {
    const char *schema;
    const char *id;
    const char *lean_version;
    const char *import_module;
    const char *spec_lean;
    const char *proof_stub_lean;
    const char *verifier_lean;
    const char *challenge_lean;
    const char *comparator_json;
    const char *spec_sha256;
    const char *challenge_sha256;
    const char *comparator_sha256;
    const char *digest;
    const char *raw_json;
} gdp_lean_handoff_result_t;

bool gdp_bridge_emit_lean(gdp_bridge_t *bridge, gdp_arena_t *arena,
                          const char *cert_doc_json, size_t cert_doc_len,
                          const char *module_name,
                          gdp_emit_lean_result_t *out_res,
                          char *err_buf, size_t err_cap);

bool gdp_bridge_prove_and_emit_lean(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                    const gdp_rule_builder_t *rb,
                                    const char *module_name, uint64_t budget,
                                    gdp_proof_t *out_proof,
                                    gdp_emit_lean_result_t *out_lean,
                                    char *err_buf, size_t err_cap);

bool gdp_bridge_emit_lean_handoff(gdp_bridge_t *bridge, gdp_arena_t *arena,
                                  const char *machine_json, size_t machine_json_len,
                                  const char *id, const char *defs,
                                  gdp_lean_handoff_result_t *out_res,
                                  char *err_buf, size_t err_cap);

#ifdef __cplusplus
}
#endif

#endif /* GDP_WIRED_H */
