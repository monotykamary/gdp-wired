#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

/*
 * Strict ISO C23 target compiled with ftlc-plugins -std=c23:
 *  - Compile-time kernel verification via __load("*.gdp.json") and __load("*.gdpcert")
 *  - Zero-cost compile-time constant struct baked directly into .rodata
 *  - [[gdp::verified]] & [[gdp::shield("ok")]] whole-program attributes + gdp_trust_report.json
 *
 * Note: FTLC 0.5.9 restricts __import(...) to C++ TUs ("'__import' is C++ only");
 * C23 programs pair __load + attributes with emit_c-generated C23 headers.
 */

typedef struct GdpCert {
    long long goal_count;
    const char *kind;
    const char *version;
    const char *sha256;
    bool proven;
    bool checked;
} GdpCert;

const GdpCert cert_json = __load("valid_cert.gdp.json");
const GdpCert cert_ext  = __load("valid_cert.gdpcert");

typedef struct budget_state {
    uint64_t cap;
    uint64_t used;
    uint64_t steps;
} budget_state_t;

[[gdp::verified]]
static bool verify_budget_state(const budget_state_t *st) {
    return st != NULL && st->used <= st->cap;
}

[[gdp::shield("ok")]]
static int charge_account(budget_state_t *st, uint64_t amt) {
    if (!verify_budget_state(st) || !cert_json.proven || !cert_json.checked) return -1;
    if (amt > st->cap - st->used) return -1;
    st->used += amt;
    st->steps++;
    return 0;
}

int main(void) {
    if (!cert_json.proven || !cert_json.checked || cert_json.goal_count != 1) return 1;
    if (!cert_ext.proven || !cert_ext.checked || strcmp(cert_json.sha256, cert_ext.sha256) != 0) return 2;
    if (strlen(cert_json.sha256) != 64) return 3;

    budget_state_t st = { .cap = 100ULL, .used = 0ULL, .steps = 0ULL };
    if (!verify_budget_state(&st)) return 4;
    if (charge_account(&st, 60ULL) != 0 || st.used != 60ULL) return 5;
    if (charge_account(&st, 50ULL) == 0 || st.used != 60ULL) return 6;
    if (!verify_budget_state(&st)) return 7;

    printf("test_c23 PASS: sha256=%s used=%llu\n", cert_json.sha256, (unsigned long long)st.used);
    return 0;
}
