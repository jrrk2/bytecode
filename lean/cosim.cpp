// cosim dir : the real RTL on dir/program.hex with the memory image dir/heap.hex, dir/globals.hex (if there), one
// line per clock cycle from the first S_FETCH, for comparison with the Lean model (Cosim.lean).  The state it
// starts from goes to dir/start.txt.  If there is a dir/room.txt, each half of the heap has only that many free words.  Stops at the first state that model does not have, and then prints the memories.
#include "Vocaml4142_vm_rtl.h"
#include "Vocaml4142_vm_rtl___024root.h"
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <vector>
typedef enum
#include "state_rtl_complete.h"
#define R(f) t->rootp->ocaml4142_vm_rtl__DOT__##f
// Protected registers are kept in f_q, with check bits in f_c; f is what the machine reads
static unsigned ecc(unsigned long long d) {
  static const unsigned long long row[7] = {0x844b12cb7ULL, 0x88952555bULL, 0x912649a6dULL, 0xa2388e38eULL, 0xc3c0f03f0ULL, 0x7c00ffc00ULL, 0x7fff00000ULL};
  unsigned c = 0; for (int k = 0; k < 7; k++) c |= (unsigned)__builtin_parityll(d & row[k]) << k; return c;
}
// A word of memory without its check bits (34:32), which the Lean model does not have
#ifndef PROTECT
#define PROTECT 0  // as the RTL's parameter: check.sh passes both
#endif
static unsigned long long word(unsigned long long w) { return PROTECT ? w & ~(7ULL << 32) : w; }
#define SET(f, v) (R(f) = R(f##_q) = (v), R(f##_c) = ecc(R(f##_q)), R(f##_r) = R(f##_q))
static std::vector<unsigned> words(std::string p) {
  std::vector<unsigned> v; unsigned x; FILE *f = fopen(p.c_str(), "r"); if (!f) return v;
  while (fscanf(f, "%x", &x) == 1) v.push_back(x);
  fclose(f); return v;
}
// arg: the word after the opcode, which for a C call is the primitive's number
static bool modelled(unsigned op, unsigned arg) {
  if (op == 93) return arg == 278 || arg == 247 || arg == 82 || arg == 356;
  if (op == 94) return arg == 12 || arg == 13 || arg == 241 || arg == 347 || arg == 58 || arg == 346 || arg == 355;
  if (op == 95) return arg == 14 || arg == 15 || arg == 68;
  return op == 79 || op == 80 || op == 81 || op == 82 || op == 83 || op == 148 || op <= 65 || (op >= 67 && op <= 71) || (op >= 73 && op <= 77) || (op >= 84 && op <= 88) || (op >= 89 && op <= 92) || op == 146 || op == 147
    || (op >= 99 && op <= 127) || op == 129 || (op >= 131 && op <= 136) || op == 139 || op == 140;
}
int main(int argc, char **argv) {
  std::map<int, std::string> name = {
    {S_FETCH,"FETCH"}, {S_DECIDE_IMM,"DECIDE_IMM"}, {S_FETCH_IMM,"FETCH_IMM"}, {S_EXEC,"EXEC"}, {S_DONE,"DONE"},
    {S_MUL_MUL,"MUL_MUL"}, {S_MUL_DONE,"MUL_DONE"}, {S_DIV_ITER,"DIV_ITER"}, {S_STACK_READ,"STACK_READ"}, {S_HEAP_READ,"HEAP_READ"},
    {S_GLOBALS_READ,"GLOBALS_READ"}, {S_PUSHACC_WRITE,"PUSHACC_WRITE"}, {S_PUSHACC_READ,"PUSHACC_READ"}, {S_ENVACC_DONE,"ENVACC_DONE"}, {S_GETFIELD_DONE,"GETFIELD_DONE"},
    {S_PUSH_RETADDR_WRITE_FRAME,"PUSH_RETADDR_WRITE_FRAME"}, {S_APPLY1_WRITE_FRAME,"APPLY1_WRITE_FRAME"}, {S_APPLY2_WRITE_FRAME,"APPLY2_WRITE_FRAME"}, {S_APPLY3_WRITE_FRAME,"APPLY3_WRITE_FRAME"}, {S_APPLY1_SETPC,"APPLY1_SETPC"},
    {S_APPLY2_SETPC,"APPLY2_SETPC"}, {S_APPLY3_SETPC,"APPLY3_SETPC"}, {S_APPTERM1_WRITE,"APPTERM1_WRITE"}, {S_APPTERM2_READ_ARGS,"APPTERM2_READ_ARGS"}, {S_APPTERM2_WRITE_ARGS,"APPTERM2_WRITE_ARGS"},
    {S_APPTERM3_READ_ARGS,"APPTERM3_READ_ARGS"}, {S_APPTERM3_WRITE_ARGS,"APPTERM3_WRITE_ARGS"}, {S_APPTERM_COPY,"APPTERM_COPY"}, {S_APPTERM1_SETPC,"APPTERM1_SETPC"}, {S_APPTERM2_SETPC,"APPTERM2_SETPC"},
    {S_APPTERM3_SETPC,"APPTERM3_SETPC"}, {S_RETURN_READ_FRAME,"RETURN_READ_FRAME"}, {S_RETURN_RESTORE,"RETURN_RESTORE"}, {S_RESTART_HDR,"RESTART_HDR"}, {S_RESTART_ARG,"RESTART_ARG"},
    {S_RESTART_ENV,"RESTART_ENV"}, {S_ALLOC_HDR,"ALLOC_HDR"}, {S_ALLOC_FIELD,"ALLOC_FIELD"}, {S_ALLOC_DONE,"ALLOC_DONE"}, {S_ALLOC_PUSH,"ALLOC_PUSH"},
    {S_CMP_TAG,"CMP_TAG"}, {S_SWITCH_TAG,"SWITCH_TAG"}, {S_SWITCH_JUMP,"SWITCH_JUMP"}, {S_GC_START,"GC_START"}, {S_GC_ROOT,"GC_ROOT"}, {S_GC_ROOT_WB,"GC_ROOT_WB"},
    {S_GC_FWD,"GC_FWD"}, {S_GC_COPY,"GC_COPY"}, {S_GC_MARK,"GC_MARK"}, {S_GC_SCAN,"GC_SCAN"}, {S_GC_SCAN_FIELD,"GC_SCAN_FIELD"},
    {S_PUSHTRAP_WRITE_FRAME,"PUSHTRAP_WRITE_FRAME"}, {S_POPTRAP,"POPTRAP"}, {S_RAISE_ENTER,"RAISE_ENTER"}, {S_RAISE_READ,"RAISE_READ"}, {S_RAISE_FRAME,"RAISE_FRAME"}, {S_ZERO_DIVIDE,"ZERO_DIVIDE"}, {S_BOUND_ERROR,"BOUND_ERROR"},
    {S_VECTLENGTH_CALC,"VECTLENGTH_CALC"}, {S_ARRBOUND_GET,"ARRBOUND_GET"}, {S_ARRBOUND_SET,"ARRBOUND_SET"}, {S_SETVECTITEM_WRITE,"SETVECTITEM_WRITE"}, {S_MAKEVECT,"MAKEVECT"}, {S_STRLEN_HDR,"STRLEN_HDR"}, {S_STRLEN_LAST,"STRLEN_LAST"}, {S_STRBOUND_HDR,"STRBOUND_HDR"}, {S_STRBOUND_LAST,"STRBOUND_LAST"}, {S_STRGET_READ,"STRGET_READ"}, {S_STREQ_HDR,"STREQ_HDR"}, {S_STREQ_WORD,"STREQ_WORD"}, {S_BYTESET_RMW,"BYTESET_RMW"}, {S_CREATE_BYTES,"CREATE_BYTES"},
    {S_GC_SCAN_WB,"GC_SCAN_WB"}, {S_GC_DONE,"GC_DONE"}, {S_GC_VERIFY,"GC_VERIFY"}, {S_GC_CHECK,"GC_CHECK"},
  };
  std::string dir = argv[1];
  auto code = words(dir + "/program.hex"), heap = words(dir + "/heap.hex"), glob = words(dir + "/globals.hex");
  auto *t = new Vocaml4142_vm_rtl;
  auto tick = [&] { t->clk = 0; t->eval(); t->clk = 1; t->eval(); };
  auto dump = [&](FILE *f) {
    for (int i = 0; i < 1 << 15; i++) if (word(R(stack_mem)[i])) fprintf(f, "s %d %llu\n", i, word(R(stack_mem)[i]));
    for (int i = 0; i < 1 << 18; i++) if (word(R(heap_mem)[i])) fprintf(f, "h %d %llu\n", i, word(R(heap_mem)[i]));
    for (int i = 0; i < 1 << 13; i++) if (word(R(globals_mem)[i])) fprintf(f, "g %d %llu\n", i, word(R(globals_mem)[i]));
  };
  t->reset = 1; t->image_heap_words = heap.size(); tick();
  t->load_we = 1;
  for (size_t i = 0; i < heap.size(); i++) { t->load_globals = 0; t->load_addr = i; t->load_data = heap[i]; tick(); }
  for (size_t i = 0; i < glob.size(); i++) { t->load_globals = 1; t->load_addr = i; t->load_data = glob[i]; tick(); }
  t->load_we = 0; tick(); t->reset = 0;
  long upsets = 0;
  unsigned q = 0, q_pc = ~0u; bool started = false;
  for (long c = 0; c < 100000000; c++) {
    if (started && t->ecc_stopped) { fprintf(stderr, " stopped by its checks, cycle %ld", c); return 3; }
    if (t->state_out == S_FETCH && !started) {
      if (FILE *g = fopen((dir + "/room.txt").c_str(), "r")) { unsigned n; if (fscanf(g, "%u", &n) == 1) { SET(hp_limit, R(hp) + n); SET(gc_semi, R(hp) + n - R(from_lo)); } fclose(g); }
      started = true; fprintf(stderr, "%d", q_pc == t->pc ? 0 : 1);
      FILE *f = fopen((dir + "/start.txt").c_str(), "w");
      fprintf(f, "%u %u %u %zu %u %u %u %u\n", t->sp, t->dbg_hp, (unsigned)R(hp_limit), heap.size(), (unsigned)R(heap_lo), (unsigned)R(gc_semi), (unsigned)R(from_lo), (unsigned)R(trapsp)); dump(f); fclose(f);
    }
    if (started) {
      auto n = name.find(t->state_out);
      if (n == name.end() || t->halted || R(uncaught_exn) || (t->state_out == S_DECIDE_IMM && !modelled(t->opcode_out, t->pc < code.size() ? code[t->pc] : 0))) { dump(stdout); if (upsets) fprintf(stderr, " %ld", upsets); return 0; }
      printf("%s %u %llu %llu %u %u %u %u %u %u %u %u %u %u %u %llu %llu %u %u %u %u\n", n->second.c_str(), t->pc, (unsigned long long)R(accu),
             (unsigned long long)R(env), t->sp, (unsigned)R(hp), R(extra_args), t->imm, t->nvars, t->offset, t->alloc_wosize,
             t->alloc_tag, R(rd_phase), (unsigned)R(gc_free), (unsigned)R(gc_scan), (unsigned long long)R(gc_val), (unsigned long long)R(gc_new),
             R(gc_infix_off), R(gc_i), R(gc_j), (unsigned)R(trapsp));
    }
    bool valid = q_pc == t->pc; unsigned next = valid ? t->pc + 1 : t->pc;
#ifdef VM_UPSET
    // An upset in one bit of one protected register (or of its check bits) in three cycles out of four; with a second
    // argument, that many bits of one word, once.  What it does must not show in the trace.
    static const int width[20] = {24, 36, 36, 8, 15, 15, 18, 7, 36, 19, 19, 19, 19, 19, 19, 19, 16, 16, 16, 3};
    static unsigned long long rnd = 88172645463325252ULL;
    auto next_rnd = [&] { rnd ^= rnd << 13; rnd ^= rnd >> 7; rnd ^= rnd << 17; return (unsigned)(rnd >> 20); };
    t->upset_reg = 31; t->upset_q = 0; t->upset_c = 0; t->upset_m = 0;
    static const int multi = argc > 2 ? atoi(argv[2]) : 0; static const char *seed = getenv("UPSET_SEED");
    if (seed) { rnd ^= strtoull(seed, 0, 0) * 0x9E3779B97F4A7C15ULL; seed = 0; }
    static const bool mem = getenv("UPSET_MEM") != nullptr;  // instead, one bit of one word written to memory
    if (mem && c == 1000 + (long)(rnd % 400)) { t->upset_m = 1ULL << (next_rnd() % 36); upsets++; }
    if (!mem && started && (multi ? c == 2000 : next_rnd() % 4 != 0)) {
      int r = next_rnd() % 20, w = width[r]; t->upset_reg = r;
      for (int left = multi ? multi : 1; left;) {
        int b = next_rnd() % (w + (multi ? 0 : 7));
        if (b < w ? (t->upset_q >> b & 1) : (t->upset_c >> (b - w) & 1)) continue;
        if (b < w) t->upset_q |= 1ULL << b; else t->upset_c |= 1 << (b - w);
        left--; upsets++;
      }
    }
#endif
    t->code_rdata = q; t->code_valid = valid; t->code_oob = q_pc >= code.size();
    tick(); q = next < code.size() ? code[next] : 0xDEADBEEF; q_pc = next;
  }
}
