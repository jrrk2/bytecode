// sim DIR [MAXCYCLES]: run a program image (tools/progimage.sh output) on ocaml4142_vm_rtl.
// Quiet and quick beside main_rtl.cpp: no trace and no comparison, for long runs.  Same fetch
// unit (block RAM with a one-word prefetch) and the same load port as ethmin_vm_core.v.
// Program output on stdout, statistics on stderr; exit 0 only for a clean halt.
#include "Vocaml4142_vm_rtl.h"
#include "verilated.h"
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
static std::vector<unsigned> load(const std::string &f) {
  std::vector<unsigned> v; unsigned x; FILE *p = fopen(f.c_str(), "r");
  if (!p) { perror(f.c_str()); exit(2); }
  while (fscanf(p, "%x", &x) == 1) v.push_back(x);
  fclose(p); return v;
}
int main(int argc, char **argv) {
  std::string d = std::string(argv[1]) + "/";
  unsigned long long max = argc > 2 ? strtoull(argv[2], nullptr, 0) : 2000000000ull;
  auto code = load(d + "program.hex"), heap = load(d + "heap.hex"), glob = load(d + "globals.hex");
  auto *t = new Vocaml4142_vm_rtl;
  auto tick = [&] { t->clk = 0; t->eval(); t->clk = 1; t->eval(); };
  t->reset = 1; t->image_heap_words = heap.size(); t->load_we = 1;
  t->load_globals = 0;
  for (size_t i = 0; i < heap.size(); i++) { t->load_addr = i; t->load_data = heap[i]; tick(); }
  t->load_globals = 1;
  for (size_t i = 0; i < glob.size(); i++) { t->load_addr = i; t->load_data = glob[i]; tick(); }
  t->load_we = 0; tick(); tick(); t->reset = 0;
  unsigned long long cyc = 0, gcs = 0; bool err = false; std::string why = "cycle limit";
  unsigned q = 0, q_pc = ~0u;
  for (; cyc < max; cyc++) {
    bool valid = q_pc == t->pc;
    unsigned next = valid ? t->pc + 1 : t->pc;
    t->code_rdata = q; t->code_valid = valid; t->code_oob = q_pc >= code.size();
    tick();
    q = next < code.size() ? code[next] : 0xDEADBEEF; q_pc = next;
    if (t->putc_valid) putchar(t->putc_char);
    gcs += t->gc_start; err |= t->dbg_err;
    if (t->trap_valid) {
      why = "stopped: trap " + std::to_string(t->trap_prim) + ", opcode " + std::to_string(t->opcode_out)
          + " (255 is an unimplemented opcode; I/O and floats need main_rtl.cpp)"; break; }
    if (t->oob_hit) { why = "stopped: fetch or index out of bounds"; break; }
    if (t->halted) { why = "halted"; break; }
  }
  fflush(stdout);
  fprintf(stderr, "%s after %llu cycles, %llu collections, dbg_err %d\n", why.c_str(), cyc, gcs, err);
  return (t->halted && !err) ? 0 : 1;
}
