#include <cstdint>
#include <cstdio>
#include <cstdlib>

struct GdpCert {
    bool proven;
    bool checked;
    long long goal_count;
    const char* kind;
    const char* version;
    const char* sha256;
};

constexpr GdpCert DIVMOD_CERT = __load("divmod.gdpfun");
static_assert(DIVMOD_CERT.proven && DIVMOD_CERT.checked && DIVMOD_CERT.goal_count >= 2);

__import("divmod.gdpfun");
__import("role_gate.gdpfun");

[[gdp::shield("allow")]]
static bool check_admin_gate(uint64_t role) {
    role_gate_params_t p = {0};
    role_gate_input_t in = { role };
    role_gate_decision_t d = role_gate_eval(&p, &in);
    return d.ok && d.flags.allow;
}

int main() {
    static_assert(divmod4_CERT.proven && divmod4_CERT.checked);
    static_assert(role_gate_CERT.proven && role_gate_CERT.checked);

    divmod4_params_t dp = { 19 };
    divmod4_input_t di = {0};
    divmod4_decision_t dr = divmod4_eval(&dp, &di);
    if (!dr.ok || dr.output.q != 4 || dr.output.r != 3) {
        std::fprintf(stderr, "divmod4_eval mismatch: ok=%d q=%llu r=%llu\n",
                     dr.ok ? 1 : 0, (unsigned long long)dr.output.q, (unsigned long long)dr.output.r);
        return 1;
    }

    if (check_admin_gate(0) || check_admin_gate(1) || !check_admin_gate(2) || check_admin_gate(3)) {
        std::fprintf(stderr, "role_gate_eval mismatch\n");
        return 2;
    }

    std::printf("FTLC .gdpfun decision tests PASS (q=%llu r=%llu)\n",
                (unsigned long long)dr.output.q, (unsigned long long)dr.output.r);
    return 0;
}
