#include <cstdio>
#include <cstdint>

__import("budget.gdp26");
static_assert(budget26_CERT.proven && budget26_CERT.checked);

[[gdp::shield("ok")]]
static bool spend26(budget26_shield_t& sh, uint64_t amt)
    pre(sh.ready)
    post(r: !r || sh.state.used <= sh.params.cap)
{
    budget26_input_t in{amt};
    budget26_step_result_t r = budget26_step(&sh.params, &sh.state, &in);
    if (!r.ok || !r.flags.ok) return false;
    sh.state = r.state;
    sh.steps++;
    return true;
}

int main() {
    budget26_params_t p{50ULL};
    budget26_shield_t sh{};
    if (!budget26_shield_init(&sh, &p)) return 1;
    if (!spend26(sh, 30ULL) || sh.state.used != 30ULL) return 2;
    if (spend26(sh, 30ULL) || sh.state.used != 30ULL) return 3;
    std::printf("test_cxx26 PASS (C++26 contracts): used=%llu\n",
                static_cast<unsigned long long>(sh.state.used));
    return 0;
}
