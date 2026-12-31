// ds <cycles> [name bit] : runs the extracted circuit, prints a hash of every register and output on every slow clock, in blocks; -a prints which LUT addresses occurred
#include "Vfabric.h"
#include "verilated.h"
#include "svdpi.h"
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <string>
#include <vector>
#include <map>
static std::vector<std::string> nm; static std::vector<uint64_t> s6, s5; static std::string target; static int tbit; static uint64_t h = 1469598103934665603ull, acc = 0; static bool hit = false;
extern "C" int lut_id(const char* n) { nm.push_back(n); s6.push_back(0); s5.push_back(0); return nm.size() - 1; }
extern "C" long long lut_flip(int i) { std::string x = nm[i]; x = x.substr(x.rfind('.') + 1); if (!target.empty() && x.find(target) != std::string::npos) { hit = true; return 1ull << tbit; } return 0; }
extern "C" void lut_see(int i, int a6, int a5, svBit q, svBit q5) { s6[i] |= 1ull << (a6 & 63); s5[i] |= 1ull << (a5 & 63); acc += (uint64_t(i) * 4 + q * 2 + q5 + 1) * 0x9E3779B97F4A7C15ull * (q * 2 + q5 + 1); }
int main(int c, char** v) {
    Verilated::commandArgs(c, v); long n = atol(v[1]); if (c > 3) { target = v[2]; tbit = atoi(v[3]); } auto* t = new Vfabric; srand(7); long bl = 0;
    for (long i = 0; i < n * 16; ++i) {
        if (i % 16 == 5) t->cpu_reset = (i / 16) < 20 || rand() % 5000 == 0;
        t->clk200_p = 1; t->clk200_n = 0; t->eval(); t->clk200_p = 0; t->clk200_n = 1; t->eval();
        h = (h ^ acc) * 1099511628211ull; acc = 0; h = (h ^ t->serial_tx ^ (uint64_t(OUTS(t)) << 1)) * 1099511628211ull;
        if (i % (n * 16 / 100) == n * 16 / 100 - 1) printf("%ld %016lx\n", bl++, h);
    }
    if (!target.empty() && !hit) { puts("NO SUCH LUT"); return 2; }
    if (getenv("SEEN")) for (size_t i = 0; i < nm.size(); ++i) printf("seen %s %016lx %016lx\n", nm[i].substr(nm[i].rfind('.') + 1).c_str(), s6[i], s5[i]);
}
