#include <string_view>

struct GdpCert {
    bool proven;
    bool checked;
    long long goal_count;
    std::string_view kind;
    std::string_view version;
    std::string_view sha256;
};

// MUST FAIL COMPILATION: tampered_cert.gdp.json does not refute the goal!
constexpr GdpCert bad = __load("tampered_cert.gdp.json");

int main() { return bad.proven ? 0 : 1; }
