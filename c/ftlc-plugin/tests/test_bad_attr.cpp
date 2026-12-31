// MUST FAIL COMPILATION: invalid SHA-256 digest in [[gdp::verified]]!
[[gdp::verified("not-a-valid-sha256-digest")]]
int bad_fn(int x) { return x; }

int main() { return bad_fn(0); }
