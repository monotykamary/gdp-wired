#include <cstdint>

// MUST FAIL COMPILATION: annotation theater!
// Function claims [[gdp::shield("ok")]] without calling any verified gdp gate/step/shield/check.
[[gdp::shield("ok")]]
static uint64_t unguarded_theater(uint64_t used, uint64_t amt) noexcept {
    return used + amt;
}

int main() {
    return unguarded_theater(1, 2) == 3 ? 0 : 1;
}
