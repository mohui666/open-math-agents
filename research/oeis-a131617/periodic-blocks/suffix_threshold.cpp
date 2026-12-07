#include <gmpxx.h>
#include <algorithm>
#include <cstring>
#include <iostream>
#include <string>
using Z = mpz_class;
int five(const Z &x) {
    char s[330];
    mpz_get_str(s, 10, x.get_mpz_t());
    int n = std::strlen(s);
    for (int i = 0; i < n; ++i)
        if (s[n - 1 - i] == '5')
            return i;
    return -1;
}
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    int w = std::stoi(argv[1]);
    unsigned bound = std::stoul(argv[2]);
    if (w < 1 || w > 9 || bound > 1000000000)
        return 2;
    Z M, base = 3, d, inv, order, e, g, u, v = 1, y = 1;
    mpz_ui_pow_ui(M.get_mpz_t(), 10, 310);
    order = 4 * (M / 10);
    mpz_ui_pow_ui(d.get_mpz_t(), 10, w);
    d -= 1;
    if (!mpz_invert(e.get_mpz_t(), d.get_mpz_t(), order.get_mpz_t()))
        return 3;
    mpz_powm(g.get_mpz_t(), base.get_mpz_t(), e.get_mpz_t(), M.get_mpz_t());
    if (!mpz_invert(u.get_mpz_t(), g.get_mpz_t(), M.get_mpz_t()))
        return 3;
    unsigned last = std::min(bound, static_cast<unsigned>(d.get_ui() - 1));
    unsigned rw = 0;
    int record = 0, recpos = 0;
    for (unsigned a = 1; a <= last; ++a) {
        v = v * u % M;
        y = 3 * y % M;
        int p = five(y);
        if (p >= 0 && std::max(2, p) <= w)
            continue;
        p = five(v);
        if (p < 0) {
            std::cout << "unresolved " << w << " " << a << std::endl;
            return 4;
        }
        int n = (std::max(2, p) + w - 1) / w;
        if (n > record) {
            record = n;
            rw = a;
            recpos = p;
        }
    }
    std::cout << "PASS " << w << " " << last << " repeat_count " << record << " witness " << rw
              << " position " << recpos << std::endl;
}
