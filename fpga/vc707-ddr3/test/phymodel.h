// phymodel.h: what software sees of V7DDRPHY and a DDR3 SODIMM through LiteDRAM's registers: delay taps, bitslips, write leveling and
// one scratch burst, with a skew of its own for each byte lane.  A register-level model: fpga/vc707-ddr3/test/phy simulates the PHY itself.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cmath>
struct PhyModel {
  // one tap is 1/16 of a bit time (78 ps of 1250): delays below are in taps
  int cdly=0, rdly[8]={0}, wdq[8]={0}, wdqs[8]={0}, rbs[8]={0}, wbs[8]={0};
  double skew[8], rskew[8], wskew[8], noise; int wlat[8], rlat[8]; bool dead[8]={0};
  uint32_t sel=0, rdphase=2, wrphase=3, control=1, cmd[4]={0}, addr[4]={0}, ba[4]={0}, wr[4][4]={{0}}, rd[4][4]={{0}}; bool wlen=false; int mr1=0;
  uint8_t dram[8][8]={{0}}; bool row=false; uint32_t rng=1; uint32_t init_done=0, init_error=0; long bad=0, bursts=0, strobes=0;
  double rnd() { rng ^= rng<<13; rng ^= rng>>17; rng ^= rng<<5; return (rng%100000)/100000.0; }
  explicit PhyModel(uint32_t seed, double noise_taps=1.0) : noise(noise_taps) {
    rng = seed*2654435761u|1; if(!rng) rng=1; for(int i=0;i<9;i++) rnd();
    double fly = 4+8*rnd();                       // fly-by: each lane's clock arrives later than the one before
    for(int m=0;m<8;m++) { skew[m]=fly*m/2.0 - 4 + 6*rnd(); rskew[m]=4+24*rnd(); wskew[m]=-3+6*rnd(); wlat[m]=(rnd()<.5)?0:2; rlat[m]=int(8*rnd()); }
  }
  static double wrap(double x, double m) { x=fmod(x,m); return x<0?x+m:x; }
  void strobe() { strobes++; if(!(mr1&0x80)||!wlen) bad++;
    for(int m=0;m<8;m++) { double ph = wrap(8+wdqs[m]-cdly-skew[m]-8+noise*(rnd()-.5), 32); uint8_t v = (!dead[m] && ph<16)?0xFF:0; setlane(0,m,v,v); } }
  void setlane(int p,int m,uint8_t a,uint8_t b) { put(rd[p],m,a); put(rd[p],m+8,b); }
  static void put(uint32_t *w,int byte,uint8_t v) { w[byte/4] = (w[byte/4] & ~(0xFFu<<(8*(byte%4)))) | (uint32_t(v)<<(8*(byte%4))); }
  static uint8_t get(const uint32_t *w,int byte) { return w[byte/4]>>(8*(byte%4)); }
  void issue(int p) { uint32_t c=cmd[p];
    if((control&0xE)!=0xE || (control&1)) { bad++; return; }
    if(!(c&1)) return;
    bool we=c&2, cas=c&4, ras=c&8;
    if(ras&&cas&&we) { if(ba[p]==1) mr1=addr[p]; }
    else if(ras&&!cas&&!we) { if(row) bad++; row=true; }
    else if(ras&&!cas&&we) row=false;
    else if(!ras&&cas&&we) { if(!row||p!=(int)wrphase||!(c&0x10)) bad++; bursts++;
      for(int m=0;m<8;m++) { uint8_t beat[8]; for(int b=0;b<8;b++) beat[b]=get(wr[b/2], m+8*(b&1));
        // DQ against DQS: half a bit apart when they have the same delay, +-5 taps of eye; then which bit DQS finds first
        double d = wdq[m]-wdqs[m]+wskew[m]; int slip=(int)floor((d+8)/16); double in=wrap(d+8,16)-8;
        double level = wrap(8+wdqs[m]-cdly-skew[m]-8+8,32); bool ok = level<24;              // DQS close enough to the clock
        for(int b=0;b<8;b++) { int i=b - wbs[m] + wlat[m] + slip; uint8_t v = (i>=0&&i<8)?beat[i]:0x5A^i;
          if(fabs(in)>5.5 || !ok || dead[m]) v ^= uint8_t(1u<<(rng>>7&7)), rnd(); dram[m][b]=v; } } }
    else if(!ras&&cas&&!we) { if(!row||p!=(int)rdphase||!(c&0x20)) bad++; bursts++;
      for(int m=0;m<8;m++) { double d=rdly[m]+rskew[m]; int slip=(int)floor(d/16); double in=d-16*slip; uint8_t beat[8];
        for(int b=0;b<8;b++) { int i=b + rbs[m] - rlat[m] - slip + 1; uint8_t v=(i>=0&&i<8)?dram[m][i]:0xC3^i;
          if(in<2.5+noise*(rnd()-.5)||in>13.5+noise*(rnd()-.5)||dead[m]) v ^= uint8_t(1u<<(rng>>9&7)); beat[b]=v; }
        for(int p2=0;p2<4;p2++) setlane(p2,m,beat[2*p2],beat[2*p2+1]); } } }
  void write(uint32_t a, uint32_t v) {
    auto each=[&](auto f){ for(int m=0;m<8;m++) if(sel>>m&1) f(m); };
    if(a>=0x1004) { int p=(a-0x1004)/0x30, r=(a-0x1004)%0x30;
      if(r==0) cmd[p]=v; else if(r==4) issue(p); else if(r==8) addr[p]=v; else if(r==12) ba[p]=v; else if(r<0x20) wr[p][3-(r-16)/4]=v; else bad++; return; }
    switch(a) { case 0: init_done=v; break; case 4: init_error=v; break; case 0x800: break; case 0x804: sel=v; break; case 0x80c: wlen=v; break; case 0x810: strobe(); break;
      case 0x814: cdly=0; break; case 0x818: cdly=(cdly+1)&31; break;
      case 0x81c: each([&](int m){rdly[m]=0;}); break; case 0x820: each([&](int m){rdly[m]=(rdly[m]+1)&31;}); break;
      case 0x824: each([&](int m){rbs[m]=0;}); break; case 0x828: each([&](int m){rbs[m]=(rbs[m]+1)&7;}); break;
      case 0x82c: each([&](int m){wdq[m]=0;}); break; case 0x830: each([&](int m){wdq[m]=(wdq[m]+1)&31;}); break;
      case 0x834: each([&](int m){wdqs[m]=0;}); break; case 0x838: each([&](int m){wdqs[m]=(wdqs[m]+1)&31;}); break;
      case 0x83c: each([&](int m){wbs[m]=0;}); break; case 0x840: each([&](int m){wbs[m]=(wbs[m]+1)&7;}); break;
      case 0x844: rdphase=v&3; break; case 0x848: wrphase=v&3; break; case 0x1000: control=v; break; default: bad++; } }
  uint32_t read(uint32_t a) {
    if(a>=0x1004) { int p=(a-0x1004)/0x30, r=(a-0x1004)%0x30; if(r>=0x20) return rd[p][3-(r-0x20)/4]; if(r>=0x10) return wr[p][3-(r-16)/4]; bad++; return 0; }
    switch(a) { case 0: return init_done; case 4: return init_error; case 0x808: return 8; case 0x844: return rdphase; case 0x848: return wrphase; case 0x1000: return control; }
    bad++; return 0; }
  // does a burst written now come back right, on every lane?
  int check() { control=0xE; row=true; cmd[wrphase]=0x17; cmd[rdphase]=0x25; int fail=0; for(int t=0;t<50;t++) { for(auto&x:wr) for(auto&y:x) { rnd(); y=rng; }
      issue(wrphase); issue(rdphase); for(int p=0;p<4;p++) for(int m=0;m<16;m++) if(get(rd[p],m)!=get(wr[p],m)) fail|=1<<(m&7); } control=1; return fail; }
};
