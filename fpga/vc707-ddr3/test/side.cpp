// side.cpp: the register bus under either side of the comparison, logging every access
#include "phymodel.h"
static PhyModel *M; static FILE *L; static uint32_t hold, latch;
static void open() { M=new PhyModel(atoi(getenv("SEED")), getenv("NOISE")?atof(getenv("NOISE")):1.0); L=fopen(getenv("TRACE"),"w"); setvbuf(L,0,_IOFBF,1<<20); if(getenv("DEAD")) M->dead[atoi(getenv("DEAD"))]=true; }
static void fin() { fclose(L); int f=M->check(); fprintf(stderr,"protocol errors %ld, bursts %ld, strobes %ld, lanes failing afterwards 0x%02x\n",M->bad,M->bursts,M->strobes,f); }
extern "C" void bus_write(unsigned long v, unsigned long a) { if(!M) open(); fprintf(L,"w %04lx %08lx\n",a,v&0xffffffff); M->write(a,v); }
extern "C" unsigned long bus_read(unsigned long a) { if(!M) open(); uint32_t v=M->read(a); fprintf(L,"r %04lx %08x\n",a,v); return v; }
extern "C" void bus_done() { fin(); }
#ifdef OCAML
#include <caml/mlvalues.h>
extern "C" value vm_io_read(value a_) { long a=Long_val(a_); if(a&1) return Val_long(latch>>16); uint32_t v=bus_read((a-0x4000)/2*4); latch=v; return Val_long(v&0xffff); }
extern "C" value vm_io_write(value a_, value v_) { long a=Long_val(a_), v=Long_val(v_); if(a==0x1005) { putchar(v); return Val_unit; } if(v>>16) { fprintf(stderr,"half too wide\n"); exit(1); }
  if(a&1) hold=v; else { bus_write(hold<<16|v,(a-0x4000)/2*4); hold=0; } return Val_unit; }
extern "C" value vm_done(value) { fflush(stdout); fin(); return Val_unit; }
#endif
