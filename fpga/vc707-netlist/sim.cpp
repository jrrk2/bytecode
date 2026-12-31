// Runs the board top for argv[1] 200 MHz clocks (default 40 million) or until the report is out, and prints what comes down the serial line.
#include "Vvc707_vm_top.h"
#include "verilated.h"
#include <cstdio>
#include <cstdlib>
#include <string>
int main(int c, char** v) {
    Verilated::commandArgs(c, v); auto* t = new Vvc707_vm_top; long n = c > 1 ? atol(v[1]) : 40000000;
    const long bit = 16 * (12500000 / 115200 + 2);      // simpleuart holds each bit for its divider + 2 clocks
    int st = 0; long at = 0; int byte = 0; std::string line; t->cpu_reset = 0;
    for (long i = 0; i < n; ++i) {
        t->clk200_p = 1; t->clk200_n = 0; t->eval(); t->clk200_p = 0; t->clk200_n = 1; t->eval();
        if (!st) { if (!t->serial_tx) { st = 1; at = i + bit + bit / 2; byte = 0; } }
        else if (i == at) {
            if (st <= 8) { byte |= t->serial_tx << (st - 1); ++st; at += bit; }
            else { st = 0; if (byte) putchar(byte); line = byte == '\n' ? "" : line + char(byte); if (line.find("cycles=") != std::string::npos && line.find(" ==", 6) != std::string::npos) { puts(""); return 0; } }
        }
    }
    puts("\n(time out)"); return 1;
}
