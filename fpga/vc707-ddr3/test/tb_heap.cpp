#include "Vvm_heap.h"
#include "verilated.h"
#include <unordered_map>
#include <cstdio>
#include <cstdlib>
#include <array>
int main(int c,char**v){ long n=atol(v[1]); srand48(atoi(v[2])); int conflict=atoi(v[3]);
  auto*t=new Vvm_heap; std::unordered_map<uint32_t,uint32_t> ideal; std::unordered_map<uint32_t,std::array<uint32_t,16>> dram;
  auto R=[](uint32_t m){return (uint32_t)(lrand48()%m);};
  auto addr=[&]{ uint32_t k=R(10); if(k<2) return R(64); if(k<4) return 65536u*4-32+R(64); uint32_t line=R(conflict); return ((1u+R(6))<<20 | line<<4 | R(16)) & 0xFFFFFFFu; };
  auto get=[&](uint32_t a){ auto i=ideal.find(a); return i==ideal.end()?0u:i->second; };
  t->clk=0;t->resetn=0;t->xh_req=0;t->l_ack=0;t->io_req=0;t->load_we=0; int wait=-1; bool outstanding=false; uint32_t ea=0,eb=0; bool ka=false,kb=false; long ops=0,ios=0,clocks=0,bad=0; bool io=false; long stuck=0;
  // the low words start at 0, as the block RAM of the board does not: load them
  for(uint32_t i=0;i<(1u<<18);i++){ t->load_we=1;t->load_addr=i;t->load_data=0; t->eval(); t->clk=1;t->eval();t->clk=0;t->eval(); } t->load_we=0;
  while(ops<n){ clocks++; if(clocks==5000||clocks==5001) {} t->resetn=clocks>5;
    // line port
    t->l_ack=0; if(t->l_req&&wait<0) wait=1+R(30); else if(wait>0&&--wait==0){ t->l_ack=1; wait=-1; auto&d=dram[t->l_addr]; if(t->l_we) for(int i=0;i<16;i++) d[i]=t->l_wdata[i]; else for(int i=0;i<16;i++) t->l_rdata[i]=d[i]; }
    t->eval(); bool ce=t->vm_ce; bool ioack=t->io_ack; uint32_t iord=t->io_rdata, a=t->xh_rd_a, b=t->xh_rd_b;
    if(ce&&!io){ if(ka&&a!=ea) { if(bad++<5) printf("op %ld A: %08x not %08x at %07x\n",ops,a,ea,t->xh_addr_a);} if(kb&&b!=eb) { if(bad++<5) printf("op %ld B: %08x not %08x at %07x\n",ops,b,eb,t->xh_addr_b);} }
    t->clk=1; t->eval();
    if(io&&ioack){ if(!t->io_we&&iord!=get(t->io_addr)) { if(bad++<5) printf("io\n"); } if(t->io_we) ideal[t->io_addr]=t->io_wdata; t->io_req=0; io=false; ios++; }
    else if(ce&&!io&&clocks>10){ stuck=0; ops++; int k=R(20);
      if(k==0){ io=true; t->io_req=1; t->io_we=R(2); t->io_addr=addr(); t->io_wdata=mrand48(); }
      else if(k<16){ bool ra=R(2), w=!ra&&R(3); bool rb=R(2)||(!ra&&!w); uint32_t x=addr(), y=R(3)?addr():((x&0x3FF)|((1+R(6))<<20)); t->xh_re_a=ra;t->xh_we_a=w;t->xh_re_b=rb; if(ra||w) t->xh_addr_a=x; if(rb) t->xh_addr_b=y;
        if(ra){ea=get(x);ka=true;} if(rb){eb=get(y);kb=true;} if(w){ t->xh_wd_a=(uint32_t)mrand48(); ideal[x]=(uint32_t)t->xh_wd_a; } t->xh_req=!t->xh_req; }
      else { t->xh_re_a=t->xh_re_b=t->xh_we_a=0; } }
    if(++stuck>5000){ printf("STUCK\n"); return 1; }
    t->clk=0; t->eval(); }
  printf("%ld operations, %ld by I/O, %ld clocks, %u misses, %u written back, %ld wrong\n",ops,ios,clocks,t->misses,t->writebacks,bad); return bad!=0; }
