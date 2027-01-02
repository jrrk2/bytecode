// simsys.cpp: the board core with its loader, a model of the DDR3 and its PHY (phymodel.h) and of LiteDRAM's port; types at the serial console.
//   simsys <script> [million clocks]     script lines: text to send (\x01 etc. understood), or "@file" to send a file as it is, or "%N" wait N thousand clocks
// The words the processor reads from its heap are compared with an ideal memory all the way.
#include "Vethmin_vm_core.h"
#include "Vethmin_vm_core___024root.h"
#include "verilated.h"
#include "phymodel.h"
#include <unordered_map>
#include <array>
#include <vector>
#include <string>
#include <fstream>
#include <sstream>
#include <cstring>
#define S(x) r->ethmin_vm_core__DOT__##x
int main(int c,char**v){
  Verilated::commandArgs(c,v); auto*t=new Vethmin_vm_core; PhyModel phy(getenv("SEED")?atoi(getenv("SEED")):7); long n=(c>2?atol(v[2]):400)*1000000L;
  std::ofstream tr; if(getenv("TRACE")) tr.open(getenv("TRACE"));
  std::vector<std::string> script; { std::ifstream f(v[1]); std::string s; while(std::getline(f,s)) { if(s[0]=='@') { std::ifstream b(s.substr(1),std::ios::binary); std::stringstream q; q<<b.rdbuf(); script.push_back(q.str()); } else script.push_back(s=="^A"?std::string(1,1):s[0]=='%'?s:s.back()=='\\'?s.substr(0,s.size()-1):s+"\r"); } }
  auto*dram=(std::array<uint32_t,16>*)calloc(1u<<24,64); auto*ideal=(uint32_t*)calloc(1u<<28,4); long checked=0,wrong=0; bool lastreq=false; // 1 GB each
  uint32_t pcs[32]={0}; long pcn=0; if(getenv("PCS")) {}
  auto chk=[&](bool&l,bool q,bool ra,bool rb,bool wa,uint32_t aa,uint32_t ab,uint32_t wd,uint32_t da,uint32_t db,char n){ if(q==l) return; l=q; if(ra){checked++; if(da!=ideal[aa]&&wrong++<5) printf("\nWRONG %c A %07x\n",n,aa);} if(rb){checked++; if(db!=ideal[ab]&&wrong++<5) printf("\nWRONG %c B %07x\n",n,ab);} if(wa) ideal[aa]=wd; };
  if(getenv("READY")) phy.init_done=1;                  // as after a calibration: the loader does not do it again
  bool seen=false; auto seen0=[&]{seen=false;};
  const int bit=atoi(getenv("BIT")?getenv("BIT"):"289");
  t->tx_axis_tready=1;t->UART_RX=1;t->sd_detect=1;t->resetn=0;t->eth_rst=1;t->drst=1;t->cmd_ready=0;t->rdata_valid=0;t->wdata_ready=0;t->wb_ack=0;
  long rst=0; size_t line=0,ch=0; int rs=0,rb=0; long rat=0; int ts=0; long tat=0,idle=0,ddr_reads=0,ddr_writes=0,held=0,run=0; std::string tail; bool typing=false; long vmc=0;
  // IMAGE=file: an OCVM image in the staging RAM from the start, where the loader finds it (mem(0,0))
  auto*r=t->rootp; if(getenv("IMAGE")){ std::ifstream b(getenv("IMAGE"),std::ios::binary); std::stringstream q; q<<b.rdbuf(); std::string d=q.str(); uint32_t len=d.size(); d.resize(0x3FFF0); d+="PREL"; for(int j=0;j<12;j++) d+=char(j<3?len>>(8*j):0);
    for(uint32_t j=0;j<65536;j++){ uint32_t w; memcpy(&w,&d[4*j],4); r->ethmin_vm_core__DOT__boot_rom__DOT__mem[j]=w; } if(getenv("PLACED")){ // the code and the rest where the loader would have put them
      uint32_t code; memcpy(&code,&d[8],4); auto put=[&](uint32_t at,uint32_t x){ dram[at>>4][at&15]=x; ideal[at]=x; }; for(uint32_t j=8;j<(len+3)/4;j++){ uint32_t w; memcpy(&w,&d[4*j],4); if(j<8+code) put(0xF000000+j-8,w); else put(0xFC00000+j-code,w); } } }
  uint32_t amask=getenv("STUCK")?~(1u<<atoi(getenv("STUCK"))):~0u;
  int lat=-1; uint32_t la=0; const char*prompt=getenv("PROMPT")?getenv("PROMPT"):"): ";
  for(long i=0;i<n;i++){ if(rst&&i<rst){t->resetn=0;t->eth_rst=1;t->drst=1;} if(i==40||(rst&&i==rst)){t->resetn=1;t->eth_rst=0;t->drst=0;}
    if(i==100&&getenv("SEMI")) S(semi_set)=atoi(getenv("SEMI"));   // small semi-spaces: collections in the DDR3
    t->ddr_done=phy.init_done&1; t->ddr_error=phy.init_error&1;
    for(int k=0;k<3;k++){ // three of LiteDRAM's clocks to one of the processor's; the first edge together
      bool go=k==0; if(k&&S(bridge__DOT__r_tgl)==S(bridge__DOT__r_ack)&&S(bridge__DOT__l_tgl)==S(bridge__DOT__l_done)&&!t->rdata_valid&&!t->wb_ack) break; // nothing crossing: LiteDRAM's side stands still
      t->eval(); bool ce=t->vm_ce_sim; if(go){ if(ce) vmc++; else held++;
        
        if(S(sb_ack)&&S(sb_we)){ uint32_t m=0; for(int b=0;b<4;b++) if(S(sb_be)>>b&1) m|=0xFFu<<8*b; auto&x=ideal[S(sb_addr)]; x=(x&~m)|(S(sb_wdata)&m); } if(S(sb_ack)&&!S(sb_we)&&ideal[S(sb_addr)]!=S(sb_rdata)&&wrong++<5) printf("\nWRONG side %07x\n",S(sb_addr));
        static bool ls=false,lg=false; if(ce){ chk(ls,S(xs_req),S(xs_re_a),S(xs_re_b),S(xs_we_a),0xF400000|S(xs_addr_a),0xF400000|S(xs_addr_b),S(xs_wd_a),S(xs_rd_a),S(xs_rd_b),'S'); chk(lg,S(xg_req),S(xg_re_a),S(xg_re_b),S(xg_we_a),0xF800000|S(xg_addr_a),0xF800000|S(xg_addr_b),S(xg_wd_a),S(xg_rd_a),S(xg_rd_b),'G'); }
        if(ce&&(uint32_t)S(pc)!=pcs[pcn&31]){ pcs[++pcn&31]=S(pc); }
        if(S(code_bank)&&S(code_kept)&&S(keep_in)){ checked++; if(S(keep_q)!=ideal[0xF000000|S(keep_pc)]&&wrong++<5) printf("\nWRONG kept %06x\n",S(keep_pc)); }
        if(S(code_bank)&&S(code_now)&&S(fetch_in_range)){ checked++; if(S(code_prog_q)!=ideal[0xF000000|S(code_q_pc)]&&wrong++<5) printf("\nWRONG code %06x\n",S(code_q_pc)); }
        if(ce&&S(xh_req)!=lastreq){ lastreq=S(xh_req);
          if(S(xh_re_a)){ checked++; if((uint32_t)S(xh_rd_a)!=ideal[S(xh_addr_a)]&&wrong++<5) printf("\nWRONG A %07x\n",S(xh_addr_a)); }
          if(S(xh_re_b)){ checked++; if((uint32_t)S(xh_rd_b)!=ideal[S(xh_addr_b)]&&wrong++<5) printf("\nWRONG B %07x\n",S(xh_addr_b)); }
          if(S(xh_we_a)) ideal[S(xh_addr_a)]=(uint32_t)S(xh_wd_a); } }
      if(go&&getenv("TAIL")&&i>=atol(getenv("TAIL"))&&i<atol(getenv("TAIL"))+(getenv("TN")?atol(getenv("TN")):40)) printf("%ld st %d rd %d i %d ph %d pc %d v %d ce %d now %d kept %d q %x kq %x\n",i,S(vm_state),S(vm__DOT__rd_phase),S(vm__DOT__alloc_i),S(vm__DOT__alloc_phase),S(pc),S(code_valid),ce,S(code_now),S(code_kept),S(code_prog_q),S(keep_q));
      bool cv=t->cmd_valid&&t->cmd_ready, wv=t->wdata_valid&&t->wdata_ready; static bool havew=false,havec=false; static std::array<uint32_t,16> w; static uint32_t wa; 
      bool we=t->cmd_we; uint32_t ad=t->cmd_addr; if(wv) for(int j=0;j<16;j++) w[j]=t->wdata[j];
      bool wb=t->wb_cyc&&!t->wb_ack; uint32_t wad=t->wb_adr*4,wd=t->wb_dat_w; bool wwe=t->wb_we;
      t->dclk=1; if(go){ t->clk_sys=1; t->eth_clk=1; if(ce) t->clk_vm_sim=1; } t->eval();
      t->wb_ack=0; if(wb){ t->wb_ack=1; if(wwe){ if(tr.is_open()){char b[40];sprintf(b,"w %04x %08x\n",wad,wd);tr<<b;} phy.write(wad,wd);} else { t->wb_dat_r=phy.read(wad); if(tr.is_open()){char b[40];sprintf(b,"r %04x %08x\n",wad,t->wb_dat_r);tr<<b;} } }
      t->rdata_valid=0; if(cv){ if(we){havec=true;wa=ad;} else {la=ad;lat=16+(rand()%8);ddr_reads++;} } if(wv) havew=true;
      if(havec&&havew){ dram[wa&amask]=w; havec=havew=false; ddr_writes++; }
      if(lat>0&&--lat==0){ lat=-1; t->rdata_valid=1; for(int j=0;j<16;j++) t->rdata[j]=dram[la&amask][j]; }
      t->cmd_ready=rand()%3==0; t->wdata_ready=rand()%3==0;
      t->dclk=0; if(go){ t->clk_sys=0;t->eth_clk=0;t->clk_vm_sim=0; } t->eval(); }
    if(!rs){ if(!t->UART_TX){rs=1;rat=i+bit+bit/2;rb=0;} }
    else if(i==rat){ if(rs<=8){rb|=t->UART_TX<<(rs-1);++rs;rat+=bit;} else {rs=0; if(rb!='\r') putchar(rb); if(rb=='\n'&&getenv("CLK")) printf("[%ld] ",i); fflush(stdout); tail+=char(rb); if(tail.size()>40) tail.erase(0,1); idle=i;} }
    if(!typing&&line<script.size()&&script[line][0]!='~'){ bool p=tail.size()>=strlen(prompt)&&tail.compare(tail.size()-strlen(prompt),strlen(prompt),prompt)==0; if(tail.size()>=2&&tail.compare(tail.size()-2,2,"# ")==0) seen=true; if(seen) p=true;
      if(p&&i-idle>60000){ if(script[line][0]=='%'){ line++; } else if(script[line][0]=='!'){ line++; rst=i+50; seen=false; tail=""; idle=i; printf("\n--- reset ---\n"); } else { typing=true;seen=false;ch=0;ts=0;tat=i;tail=""; } } }
    if(!typing&&line<script.size()&&script[line][0]=='~'){ static long t0=0; static size_t l0=~0u; if(l0!=line){l0=line;t0=i;} if(i>t0+atol(script[line].c_str()+1)*1000000L){ script[line]="\x03"; typing=true;seen0();ch=0;ts=0;tat=i;tail=""; } }
    if(typing&&i>=tat){ if(ts==0)t->UART_RX=0; else if(ts<=8) t->UART_RX=(script[line][ch]>>(ts-1))&1; else t->UART_RX=1; tat=i+bit; if(++ts==11){ts=0; if(++ch==script[line].size()){typing=false;++line;tail="";} } }
    if(line==script.size()&&!typing&&i-idle>(getenv("QUIET")?atol(getenv("QUIET")):20000000L)){ printf("\n[quiet after %ld clocks]",idle); break; } }
  printf("\nstate %d, hp %x, sp %x, io_state %d, trap %d prim %x\n",S(vm_state),S(vm_hp),S(vm_sp),S(io_state),S(trap_valid),S(trap_prim));
  printf("pc %d valid %d here %d hit %d qpc %d range %d words %d rdata %x ce %d; icache st %d f_q_addr %x a %x; arb busy %d who %d\n",S(pc),S(code_valid),S(code_here),S(code_hit),S(code_q_pc),S(fetch_in_range),S(prog_words),S(code_prog_q),t->vm_ce_sim,S(code__DOT__st),S(code__DOT__f_q_addr),S(code__DOT__a),S(arb__DOT__busy),S(arb__DOT__who));
  if(getenv("LAST")) for(int z=0;z<0;z++); printf("rd_phase %d alloc_i %d alloc_prefix %d alloc_wosize %d alloc_nfuncs %d alloc_phase %d alloc_table %d alloc_fn_i %d alloc_use_accu %d opcode %d\n",S(vm__DOT__rd_phase),S(vm__DOT__alloc_i),S(vm__DOT__alloc_prefix),S(vm__DOT__alloc_wosize),S(vm__DOT__alloc_nfuncs),S(vm__DOT__alloc_phase),S(vm__DOT__alloc_table),S(vm__DOT__alloc_fn_i),S(vm__DOT__alloc_use_accu),S(vm__DOT__opcode));
  printf("\npc:"); for(int k=0;k<32;k++) printf(" %d",pcs[(pcn+k)&31]); puts("");
  printf("\n%ld clocks given to the processor, %ld held (%.1f%%); DDR3 lines read %ld, written %ld; PHY protocol errors %ld, lanes bad 0x%02x; %ld reads compared, %ld wrong\n",vmc,held,100.0*held/(vmc+held),ddr_reads,ddr_writes,phy.bad,phy.check(),checked,wrong); return 0; }
