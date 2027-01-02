// random work on both data caches at once, the side port with bytes, and fetches that go on all the while, against an ideal memory; first with no DDR3
#include "Vtb.h"
#include "verilated.h"
#include <unordered_map>
#include <array>
#include <cstdio>
#include <cstdlib>
typedef uint32_t u; 
int main(int c,char**v){ long n=atol(v[1]); srand48(atoi(v[2])); u nl=atoi(v[3]); auto*t=new Vtb; std::unordered_map<u,u> ideal; std::unordered_map<u,std::array<u,16>> dram; auto R=[](u m){return (u)(lrand48()%m);};
  auto get=[&](u a){auto i=ideal.find(a);return i==ideal.end()?0u:i->second;}; bool rdy=false;
  auto addr=[&](int k){ u base=(u)(k+1)<<24; return rdy? base|R(5)<<14|R(nl)<<4|R(16) : base|R(16384); };
  long ops=0,bad=0,stuck=0,side=0,fet=0,ck=0; bool ka[2]={0},kb[2]={0}; u ea[2],eb[2]; int wait=-1; bool io=false; u fa=addr(2),fp=0; bool fv=false; 
  auto ra=[&](int i){return i?t->ra1:t->ra0;}; auto rb=[&](int i){return i?t->rb1:t->rb0;};
  while(ops<n){ ck++; t->resetn=ck>5; if(!rdy&&ops>n/4&&!io){ rdy=true; t->ready=1; }
    t->l_ack=0; if(t->l_req&&wait<0) wait=1+R(25); else if(wait>0&&--wait==0){ t->l_ack=1;wait=-1; if(!rdy) bad++; auto&d=dram[t->l_addr]; for(int i=0;i<16;i++) if(t->l_we) d[i]=t->l_wdata[i]; else t->l_rdata[i]=d[i]; }
    t->f_want=0; t->eval(); bool hit=t->f_hit&&fv; if(hit){ fet++; if(t->f_q!=get(fp)) { if(bad++<5) printf("fetch %07x: %08x not %08x\n",fp,t->f_q,get(fp)); } if(R(3)) fa=addr(2); else fa=(fa&~0xFFu)|((fa+1)&0xFF); } else if(fv&&rdy) t->f_want=1; t->f_addr=fa; t->eval();
    bool ce=t->vm_ce,ack=t->sack; u rd=t->srd; if(ce&&!io) for(int i=0;i<2;i++){ if(ka[i]&&ra(i)!=ea[i]) if(bad++<5) printf("A%d\n",i); if(kb[i]&&rb(i)!=eb[i]) if(bad++<5) printf("B%d\n",i); }
    u fnew=t->f_addr; t->clk=1;t->eval(); fp=fnew; fv=ck>1100;
    if(io&&ack){ u a=t->saddr; if(!t->swe){ if(rd!=get(a)) if(bad++<5) printf("side %07x\n",a); } else { u m=0; for(int b=0;b<4;b++) if(t->sbe>>b&1) m|=0xFFu<<8*b; ideal[a]=(get(a)&~m)|(t->swd&m); } t->sreq=0;io=false;side++;stuck=0; }
    else if(ce&&!io&&ck>1100){ ops++;stuck=0; if(R(8)==0){ io=true; int k=R(rdy?3:2); t->sreq=1<<k; t->swe=R(2); t->sbe=1+R(15); t->saddr=addr(k); t->swd=mrand48(); }
      else for(int i=0;i<2;i++) if(R(3)){ bool r=R(2),w=!r&&R(3),b=R(2)||(!r&&!w); u x=addr(i),y=addr(i); u wd=mrand48(); t->rea=(t->rea&~(1<<i))|r<<i; t->wea=(t->wea&~(1<<i))|w<<i; t->reb=(t->reb&~(1<<i))|b<<i; if(r||w){if(i)t->aa1=x;else t->aa0=x;} if(b){if(i)t->ab1=y;else t->ab0=y;} if(r){ea[i]=get(x);ka[i]=1;} if(b){eb[i]=get(y);kb[i]=1;} if(w){ if(i)t->wd1=wd;else t->wd0=wd; ideal[x]=wd;} t->q^=1<<i; } }
    if(++stuck>5000){puts("STUCK");return 1;} t->clk=0;t->eval(); }
  printf("%ld operations, %ld by the side port, %ld fetches, %ld clocks, lost %d: %ld wrong\n",ops,side,fet,ck,t->lost,bad); return bad!=0; }
