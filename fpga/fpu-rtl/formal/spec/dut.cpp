// reads "op a b want" (hex; op as in fpu_hardfloat), compares; any NaN equals any NaN
#include "Vfpu_hardfloat.h"
#include "verilated.h"
#include <cstdio>
#include <cstdint>
#include <cstdlib>
static Vfpu_hardfloat*d; static void tick(){d->clk=0;d->eval();d->clk=1;d->eval();}
static bool nan(uint64_t x){return (x<<1)>0xffe0000000000000ull;}
int main(int c,char**v){ long max=c>1?atol(v[1]):1L<<60; d=new Vfpu_hardfloat; d->resetn=0;d->start=0;for(int i=0;i<8;i++)tick();d->resetn=1;tick();
 char l[256]; long n=0,bad=0; int op; unsigned long a,b,w;
 while(n<max&&fgets(l,256,stdin)){ if(sscanf(l,"%d %lx %lx %lx",&op,&a,&b,&w)!=4)continue; d->op=op;d->a=a;d->b=b;d->start=1;tick();d->start=0;int t=0;while(!d->done&&t<500){tick();t++;}
  uint64_t r=(op>=5&&op<=7)?d->flag:d->result; bool ok=d->done&&(((op<5||op==8||op==9)&&nan(w))?nan(r):r==w); n++; if(!ok&&bad++<5)printf("op %d a %016lx b %016lx got %016lx want %016lx\n",op,a,b,r,w); tick(); }
 printf("%ld cases, %ld wrong\n",n,bad);return bad!=0;}
