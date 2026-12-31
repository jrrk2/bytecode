// The VM, comp.ml and the logic around them (ethmin_vm_core) without the Ethernet PHY: types the lines of a file at the prompt over the serial line, prints what comes back.
//   sim <lines> [million clocks, default 400]
#include "Vethmin_vm_core.h"
#include "verilated.h"
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <vector>
int main(int c, char** v) {
    Verilated::commandArgs(c, v); auto* t = new Vethmin_vm_core; std::vector<std::string> in; std::string s; std::ifstream f(v[1]); while (std::getline(f, s)) in.push_back(s + "\r");
    const int bit = 33333333 / 115200 + 2; const long n = (c > 2 ? atol(v[2]) : 400) * 1000000L;
    t->tx_axis_tready = 1; t->pcspma_status = 0; t->UART_RX = 1; t->DIP = 0; t->BTN = 0; t->sd_detect = 1; t->rx_axis_tvalid = 0; t->resetn = 0; t->eth_rst = 1;
    size_t line = 0, ch = 0; int rs = 0, rb = 0; long rat = 0; int ts = 0; long tat = 0; bool typing = false, ready = false; std::string tail; long quiet = 0;
    for (long i = 0; i < n; ++i) {
        if (i == 40) { t->resetn = 1; t->eth_rst = 0; }
        t->clk_sys = 1; t->eth_clk = 1; t->eval(); t->clk_sys = 0; t->eth_clk = 0; t->eval();
        if (!rs) { if (!t->UART_TX) { rs = 1; rat = i + bit + bit / 2; rb = 0; } }                       // receive
        else if (i == rat) {
            if (rs <= 8) { rb |= t->UART_TX << (rs - 1); ++rs; rat += bit; }
            else { rs = 0; if (rb != '\r') putchar(rb); fflush(stdout); tail += char(rb); if (tail.size() > 2) tail.erase(0, 1); if (!typing && tail == "# ") { ready = true; quiet = i; } }
        }
        if (ready && i - quiet > 100000) { ready = false; if (line == in.size()) { printf("\n[%ld clocks]\n", i); return 0; } typing = true; ch = 0; ts = 0; tat = i; tail = ""; }
        if (typing && i >= tat) {                                                                        // send
            if (ts == 0) t->UART_RX = 0; else if (ts <= 8) t->UART_RX = in[line][ch] >> (ts - 1) & 1; else t->UART_RX = 1;
            tat = i + bit; if (++ts == 12) { ts = 0; tat = i + 40 * bit; if (++ch == in[line].size()) { typing = false; ++line; tail = ""; } }
        }
    }
    puts("\n(time out)"); return 1;
}
