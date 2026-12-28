// cosim dir : the real RTL on dir/program.hex with the memory image dir/heap.hex, dir/globals.hex (if there), one
// line per clock cycle from the first S_FETCH, for comparison with the Lean model (Cosim.lean).  The state it
// starts from goes to dir/start.txt.  If there is a dir/room.txt, each half of the heap has only that many free words.  Stops at the first state that model does not have, and then prints the memories.
#include "Vocaml4142_vm_rtl.h"
#include "Vocaml4142_vm_rtl___024root.h"
#include <cstdio>
#include <map>
#include <string>
#include <vector>
typedef enum
#include "state_rtl_complete.h"
#define R(f) t->rootp->ocaml4142_vm_rtl__DOT__##f
static std::vector<unsigned> words(std::string p) {
  std::vector<unsigned> v; unsigned x; FILE *f = fopen(p.c_str(), "r"); if (!f) return v;
  while (fscanf(f, "%x", &x) == 1) v.push_back(x);
  fclose(f); return v;
}
static bool modelled(unsigned op) {
  return op <= 65 || (op >= 67 && op <= 71) || (op >= 73 && op <= 77) || (op >= 84 && op <= 88) || (op >= 89 && op <= 92) || op == 146 || op == 147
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
    {S_PUSHTRAP_WRITE_FRAME,"PUSHTRAP_WRITE_FRAME"}, {S_POPTRAP,"POPTRAP"}, {S_RAISE_ENTER,"RAISE_ENTER"}, {S_RAISE_READ,"RAISE_READ"}, {S_RAISE_FRAME,"RAISE_FRAME"}, {S_ZERO_DIVIDE,"ZERO_DIVIDE"},
    {S_GC_SCAN_WB,"GC_SCAN_WB"}, {S_GC_DONE,"GC_DONE"}, {S_GC_VERIFY,"GC_VERIFY"}, {S_GC_CHECK,"GC_CHECK"},
  };
  std::string dir = argv[1];
  auto code = words(dir + "/program.hex"), heap = words(dir + "/heap.hex"), glob = words(dir + "/globals.hex");
  auto *t = new Vocaml4142_vm_rtl;
  auto tick = [&] { t->clk = 0; t->eval(); t->clk = 1; t->eval(); };
  auto dump = [&](FILE *f) {
    for (int i = 0; i < 1 << 15; i++) if (R(stack_mem)[i]) fprintf(f, "s %d %llu\n", i, (unsigned long long)R(stack_mem)[i]);
    for (int i = 0; i < 1 << 18; i++) if (R(heap_mem)[i]) fprintf(f, "h %d %llu\n", i, (unsigned long long)R(heap_mem)[i]);
    for (int i = 0; i < 1 << 13; i++) if (R(globals_mem)[i]) fprintf(f, "g %d %llu\n", i, (unsigned long long)R(globals_mem)[i]);
  };
  t->reset = 1; t->image_heap_words = heap.size(); tick();
  t->load_we = 1;
  for (size_t i = 0; i < heap.size(); i++) { t->load_globals = 0; t->load_addr = i; t->load_data = heap[i]; tick(); }
  for (size_t i = 0; i < glob.size(); i++) { t->load_globals = 1; t->load_addr = i; t->load_data = glob[i]; tick(); }
  t->load_we = 0; tick(); t->reset = 0;
  unsigned q = 0, q_pc = ~0u; bool started = false;
  for (long c = 0; c < 100000000; c++) {
    if (t->state_out == S_FETCH && !started) {
      if (FILE *g = fopen((dir + "/room.txt").c_str(), "r")) { unsigned n; if (fscanf(g, "%u", &n) == 1) { R(hp_limit) = R(hp) + n; R(gc_semi) = R(hp) + n - R(from_lo); } fclose(g); }
      started = true; fprintf(stderr, "%d", q_pc == t->pc ? 0 : 1);
      FILE *f = fopen((dir + "/start.txt").c_str(), "w");
      fprintf(f, "%u %u %u %zu %u %u %u %u\n", t->sp, t->dbg_hp, (unsigned)R(hp_limit), heap.size(), (unsigned)R(heap_lo), (unsigned)R(gc_semi), (unsigned)R(from_lo), (unsigned)R(trapsp)); dump(f); fclose(f);
    }
    if (started) {
      auto n = name.find(t->state_out);
      if (n == name.end() || t->halted || R(uncaught_exn) || (t->state_out == S_DECIDE_IMM && !modelled(t->opcode_out))) { dump(stdout); return 0; }
      printf("%s %u %llu %llu %u %u %u %u %u %u %u %u %u %u %u %llu %llu %u %u %u %u\n", n->second.c_str(), t->pc, (unsigned long long)R(accu),
             (unsigned long long)R(env), t->sp, (unsigned)R(hp), R(extra_args), t->imm, t->nvars, t->offset, t->alloc_wosize,
             t->alloc_tag, R(rd_phase), (unsigned)R(gc_free), (unsigned)R(gc_scan), (unsigned long long)R(gc_val), (unsigned long long)R(gc_new),
             R(gc_infix_off), R(gc_i), R(gc_j), (unsigned)R(trapsp));
    }
    bool valid = q_pc == t->pc; unsigned next = valid ? t->pc + 1 : t->pc;
    t->code_rdata = q; t->code_valid = valid; t->code_oob = q_pc >= code.size();
    tick(); q = next < code.size() ? code[next] : 0xDEADBEEF; q_pc = next;
  }
}
