#include <string_view>

struct GdpCert {
    bool proven;
    bool checked;
    long long goal_count;
    std::string_view kind;
    std::string_view version;
    std::string_view sha256;
};

constexpr GdpCert real_cert = __load("valid_cert.gdp.json");

// MUST FAIL COMPILATION: well-formed 64-hex SHA-256, but NOT kernel-verified in this build!
[[gdp::verified("sha256:0000000000000000000000000000000000000000000000000000000000000000")]]
static bool forged_digest_fn() noexcept {
    return real_cert.proven;
}

int main() { return forged_digest_fn() ? 0 : 1; }
