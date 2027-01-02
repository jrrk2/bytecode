
#include "Vchain.h"
#include "verilated.h"
#include <unordered_map>
#include <cstdio>
#include <cstdlib>
Vchain*t; long ck=0; double now=0,nc=0,nd=0; double PC,PD;
// two unrelated clocks: runs to just before the next rising edge of clk
void step(){ while(nd<nc){ t->dclk=1;t->eval();t->dclk=0;t->eval();nd+=PD; } t->clk=0;t->eval(); nc+=PC; ck++; }
void edge(){ t->clk=1;t->eval(); }
uint16_t reg(int a,int half,int wr,int v){ t->reg_go=1;t->reg_write=wr;t->reg_half=half;t->reg_word=a/4;t->reg_wdata=v; step();edge(); t->reg_go=0; for(int i=0;i<1000;i++){ step(); if(t->reg_done){ uint16_t r=t->reg_rdata; edge(); return r; } edge(); } puts("register bus stuck"); exit(1); }
int main(int c,char**v){ long n=atol(v[1]); srand48(atoi(v[2])); PC=atof(v[3]); PD=10; t=new Vchain; std::unordered_map<uint32_t,uint32_t> ideal; auto R=[](uint32_t m){return (uint32_t)(lrand48()%m);};
  auto addr=[&]{ uint32_t k=R(10); uint32_t x; if(k<5) x=(1+R(4))<<22|R(4096); else if(k<8) x=R(1u<<28)&~0xF0000u; else x=(R(8)<<20|R(3)<<14|R(64))+0x1000000; if(x<(1u<<18)) x|=1u<<20; return x; };
  auto get=[&](uint32_t a){auto i=ideal.find(a);return i==ideal.end()?0u:i->second;};
  t->resetn=0;t->drst=1; for(int i=0;i<20;i++){step();edge();} t->resetn=1;t->drst=0; for(int i=0;i<3000;i++){step();edge();}
  reg(0x1014,1,1,0xDEAD); reg(0x1014,0,1,0xBEEF); uint32_t lo=reg(0x1014,0,0,0),hi=reg(0x1014,1,0,0); printf("register read back %04x%04x; ",hi,lo); if(lo!=0xBEEF||hi!=0xDEAD) return 1;
  reg(0x1000,0,1,0xE); reg(0x1000,0,1,1); reg(0,0,1,1); for(int i=0;i<50;i++){step();edge();} if(!t->init_done) { puts("not done"); return 1; }
  bool ka=0,kb=0,io=0; uint32_t ea=0,eb=0; long ops=0,bad=0,stuck=0,s0=ck;
  while(ops<n){ step(); bool ce=t->vm_ce,ack=t->io_ack; uint32_t rd=t->io_rdata; if(ce&&!io){ if(ka&&(uint32_t)t->xh_rd_a!=ea) bad++; if(kb&&(uint32_t)t->xh_rd_b!=eb) bad++; } edge();
    if(io&&ack){ if(!t->io_we&&rd!=get(t->io_addr)) bad++; if(t->io_we) ideal[t->io_addr]=t->io_wdata; t->io_req=0;io=0;stuck=0; }
    else if(ce&&!io){ ops++;stuck=0; int k=R(20); if(k==0){io=1;t->io_req=1;t->io_we=R(2);t->io_addr=addr();t->io_wdata=mrand48();} else if(k<16){ bool ra=R(2),w=!ra&&R(3),rb=R(2)||(!ra&&!w); uint32_t x=addr(),y=addr(); t->xh_re_a=ra;t->xh_we_a=w;t->xh_re_b=rb; if(ra||w)t->xh_addr_a=x; if(rb)t->xh_addr_b=y; if(ra){ea=get(x);ka=1;} if(rb){eb=get(y);kb=1;} if(w){t->xh_wd_a=(uint32_t)mrand48();ideal[x]=(uint32_t)t->xh_wd_a;} t->xh_req=!t->xh_req; } else t->xh_re_a=t->xh_re_b=t->xh_we_a=0; }
    if(++stuck>20000){puts("STUCK");return 1;} }
  printf("%ld operations, %ld clocks, %u misses (%.1f clocks each), %u lines written, %zu words live, %ld wrong\n",ops,ck-s0,t->misses,(ck-s0-ops)*1.0/t->misses,t->writebacks,ideal.size(),bad); return bad!=0; }
