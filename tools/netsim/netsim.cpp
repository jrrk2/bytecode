// netsim: simulate a mapped netlist (--map-only-output JSON) and inject faults into its cells.
// One clock domain (every clock pin sees the same edge) unless stated; cells: LUT*, FD*, CARRY4, MUXF7/8, RAM64X1D,
// RAM256X1S, IBUF, OBUF, BUFG.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <map>
#include <sstream>
#include <cstring>
#include <string>
#include <unordered_map>
#include <vector>
struct J { std::string s; std::vector<std::pair<std::string,J>> o; std::vector<J> a; char k=0;
  const J* get(const std::string&n) const { for(auto&p:o) if(p.first==n) return &p.second; return nullptr; } };
struct P { const std::string&t; size_t i=0; void ws(){while(i<t.size()&&isspace((unsigned char)t[i]))i++;}
  std::string str(){std::string r;i++;while(t[i]!='"'){if(t[i]=='\\')i++;r+=t[i++];}i++;return r;}
  J val(){ws();J j;if(t[i]=='{'){j.k='o';i++;ws();while(t[i]!='}'){ws();auto n=str();ws();i++;j.o.emplace_back(n,val());ws();if(t[i]==',')i++;ws();}i++;}
   else if(t[i]=='['){j.k='a';i++;ws();while(t[i]!=']'){j.a.push_back(val());ws();if(t[i]==',')i++;ws();}i++;}
   else if(t[i]=='"'){j.k='s';j.s=str();}else{j.k='n';while(i<t.size()&&!strchr(",]} \n",t[i]))j.s+=t[i++];}return j;} };
struct Cell { std::string type,name,rail; std::vector<int> in,out; std::vector<uint8_t> init; int kind; std::vector<int> reg; bool cut() const { return kind==8|| reg[3]||(!reg[4]&&(reg[2]||(reg[0]&&reg[1]))); } };
struct Dsp { int64_t a1=0,a2=0,b1=0,b2=0,m=0; unsigned __int128 p=0; };
struct Net { std::vector<uint8_t> v; std::vector<Cell> c; std::vector<int> order, ffs, rams, dsps, brams; std::map<int,std::vector<uint8_t>> bo; std::map<int,Dsp> ds; std::map<std::string,std::pair<std::string,std::vector<int>>> ports;
  int force=-1; uint8_t forceV=0;
  void load(const char*f,const std::string&top){ std::ifstream is(f); std::stringstream ss; ss<<is.rdbuf(); std::string t=ss.str(); P p{t}; J j=p.val();
    const J*m=j.get("modules"); const J*mod=m->get(top); if(!mod) mod=&m->o[0].second; std::unordered_map<std::string,int> id; v={0,1};
    auto net=[&](const J&b){ if(b.k=='s') return b.s=="1"?1:0; auto it=id.find(b.s); if(it!=id.end()) return it->second; int n=v.size(); v.push_back(0); id[b.s]=n; return n; };
    for(auto&pp:mod->get("ports")->o){ std::vector<int> b; for(auto&x:pp.second.get("bits")->a) b.push_back(net(x)); ports[pp.first]={pp.second.get("direction")->s,b}; }
    for(auto&cc:mod->get("cells")->o){ Cell q; q.name=cc.first; q.type=cc.second.get("type")->s; if(auto*a=cc.second.get("attributes")) if(auto*r=a->get("DUAL_RAIL")) q.rail=r->s;
      auto*con=cc.second.get("connections"); auto pin=[&](const char*n,int k=0){ auto*x=con->get(n); return x&&(int)x->a.size()>k?net(x->a[k]):0; };
      std::string in; if(auto*x=cc.second.get("parameters")->get("INIT")) in=x->s; for(size_t i=in.size();i-->0;) q.init.push_back(in[i]=='1');
      const std::string&y=q.type; if(y.substr(0,3)=="LUT"){ q.kind=0; for(int i=0;i<y[3]-'0';i++) q.in.push_back(pin(("I"+std::to_string(i)).c_str())); q.out={pin("O")}; }
      else if(y=="CARRY4"){ q.kind=1; q.in={pin("CI"),pin("CYINIT")}; for(int i=0;i<4;i++) q.in.push_back(pin("S",i)); for(int i=0;i<4;i++) q.in.push_back(pin("DI",i)); for(int i=0;i<4;i++) q.out.push_back(pin("O",i)); for(int i=0;i<4;i++) q.out.push_back(pin("CO",i)); }
      else if(y=="MUXF7"||y=="MUXF8"){ q.kind=2; q.in={pin("I0"),pin("I1"),pin("S")}; q.out={pin("O")}; }
      else if(y=="IBUF"||y=="OBUF"||y=="BUFG"){ q.kind=3; q.in={pin("I")}; q.out={pin("O")}; }
      else if(y.substr(0,2)=="FD"){ q.kind=4; const char*r=y[3]=='E'&&y[2]=='R'?"R":y[2]=='S'?"S":y[2]=='C'?"CLR":"PRE"; q.in={pin("D"),pin("CE"),pin(r)}; q.out={pin("Q")}; q.init.resize(1); q.init.push_back(y[2]=='S'||y[2]=='P'); if(y.back()=='1'){fprintf(stderr,"negedge\n");exit(2);} }
      else if(y=="RAM64X1D"){ q.kind=5; q.init.resize(64); for(int i=0;i<6;i++) q.in.push_back(pin(("A"+std::to_string(i)).c_str())); for(int i=0;i<6;i++) q.in.push_back(pin(("DPRA"+std::to_string(i)).c_str())); q.in.push_back(pin("D")); q.in.push_back(pin("WE")); q.out={pin("SPO"),pin("DPO")}; }
      else if(y=="RAM256X1S"){ q.kind=6; q.init.resize(256); for(int i=0;i<8;i++) q.in.push_back(pin("A",i)); q.in.push_back(pin("D")); q.in.push_back(pin("WE")); q.out={pin("O")}; }
      else if(y=="DUAL_RAIL_ERROR") continue;
      else if(y=="RAMB36E1"){ q.kind=8; auto*pa=cc.second.get("parameters"); auto num=[&](const char*n){auto*x=pa->get(n);return x?(int)strtol(x->s.c_str(),0,2):0;};
        auto str=[&](const char*n){auto*x=pa->get(n);return x?x->s:std::string();}; if(pa->get("RAM_EXTENSION_A")&&str("RAM_EXTENSION_A")!="NONE"){fprintf(stderr,"bram cascade\n");exit(2);}
        q.init.assign(36864,0); for(int k=0;k<144;k++){ char nm[12]; sprintf(nm,k<128?"INIT_%02X":"INITP_%02X",k<128?k:k-128); std::string b=str(nm); for(size_t i=0;i<b.size()&&i<256;i++) q.init[k*256+i]=b[b.size()-1-i]=='1'; }
        for(int p=0;p<2;p++){ const char*A=p?"ADDRBWRADDR":"ADDRARDADDR",*D=p?"DIBDI":"DIADI",*DP=p?"DIPBDIP":"DIPADIP",*W=p?"WEBWE":"WEA",*EN=p?"ENBWREN":"ENARDEN",*O=p?"DOBDO":"DOADO",*OP=p?"DOPBDOP":"DOPADOP"; std::string md=str(p?"WRITE_MODE_B":"WRITE_MODE_A");
          q.reg.push_back(num(p?"READ_WIDTH_B":"READ_WIDTH_A")); q.reg.push_back(num(p?"WRITE_WIDTH_B":"WRITE_WIDTH_A")); q.reg.push_back(md=="READ_FIRST"?1:md=="NO_CHANGE"?2:0);
          for(int i=0;i<15;i++)q.in.push_back(pin(A,i)); for(int i=0;i<32;i++)q.in.push_back(pin(D,i)); for(int i=0;i<4;i++)q.in.push_back(pin(DP,i)); for(int i=0;i<4;i++)q.in.push_back(pin(W,i)); q.in.push_back(pin(EN));
          for(int i=0;i<32;i++)q.out.push_back(pin(O,i)); for(int i=0;i<4;i++)q.out.push_back(pin(OP,i)); } }
      else if(y=="DSP48E1"){ q.kind=7; auto*pa=cc.second.get("parameters"); auto reg=[&](const char*n){auto*x=pa->get(n);return x?(int)strtol(x->s.c_str(),0,2):0;};
        q.reg={reg("AREG"),reg("BREG"),reg("MREG"),reg("PREG"),pa->get("USE_MULT")->s=="NONE",(int)(con->get("OPMODE")->a[5].s=="1"&&con->get("OPMODE")->a[4].s!="1")};
        if(con->get("OPMODE")->a[6].s=="1"){fprintf(stderr,"cascade\n");exit(2);}
        for(int i=0;i<30;i++)q.in.push_back(pin("A",i)); for(int i=0;i<18;i++)q.in.push_back(pin("B",i)); for(int i=0;i<48;i++)q.in.push_back(pin("C",i));
        for(const char*z:{"CARRYIN","CEA1","CEA2","RSTA","CEB1","CEB2","RSTB","CEM","RSTM","CEP","RSTP"}) q.in.push_back(pin(z)); for(int i=0;i<48;i++)q.out.push_back(pin("P",i)); if(con->get("CARRYOUT")) q.out.push_back(pin("CARRYOUT",3)); }
      else { fprintf(stderr,"no model of %s\n",y.c_str()); exit(2); } c.push_back(q); }
    std::vector<int> drv(v.size(),-1); for(size_t i=0;i<c.size();i++) for(int o:c[i].out) if(o>1&&c[i].kind!=4) drv[o]=i;
    std::vector<char> st(c.size()); std::function<void(int)> go=[&](int i){ if(st[i]==2) return; if(st[i]==1){fprintf(stderr,"loop at %s\n",c[i].name.c_str());exit(2);} st[i]=1; for(int n:c[i].in) if(drv[n]>=0&&!(c[i].kind>=7&&c[i].cut())) go(drv[n]); st[i]=2; order.push_back(i); };
    for(size_t i=0;i<c.size();i++){ if(c[i].kind==4) ffs.push_back(i); else go(i); if(c[i].kind==5||c[i].kind==6) rams.push_back(i); if(c[i].kind==7) dsps.push_back(i); if(c[i].kind==8) brams.push_back(i);} reset(); }
  std::vector<std::vector<uint8_t>> mem;
  void reset(){ for(int i:dsps) ds[i]=Dsp{}; mem.assign(c.size(),{}); for(int i:brams){ mem[i]=c[i].init; bo[i].assign(72,0);} for(int i:dsps) ds[i]=Dsp{}; for(int i:rams) mem[i]=c[i].init; for(int i:ffs) v[c[i].out[0]]=c[i].init[0]; }
  int64_t bits(const Cell&q,int o,int n,bool sg){ int64_t r=0; for(int k=0;k<n;k++) r|=(int64_t)v[q.in[o+k]]<<k; if(sg&&n<64&&(r>>(n-1)&1)) r-=(int64_t)1<<n; return r; }
  unsigned __int128 dsum(int i){ const Cell&q=c[i]; Dsp&d=ds[i]; int64_t A=q.reg[0]?d.a2:bits(q,0,30,true),B=q.reg[1]?d.b2:bits(q,30,18,true); unsigned __int128 M48=((unsigned __int128)1<<48)-1;
    if(q.reg[4]) return ((unsigned __int128)((((uint64_t)A&0x3fffffff)<<18)|((uint64_t)B&0x3ffff)))+(unsigned __int128)((uint64_t)bits(q,48,48,false))+v[q.in[96]];
    int64_t aa=A&0x1ffffff; if(aa>>24) aa-=1<<25; int64_t m=q.reg[2]?d.m:aa*B; return ((unsigned __int128)(uint64_t)m&M48)+(q.reg[5]?d.p&M48:0)+v[q.in[96]]; }
  void dclock(int i,Dsp&n){ const Cell&q=c[i]; Dsp&d=ds[i]; n=d; auto I=[&](int k){return v[q.in[96+k]];}; int64_t A=bits(q,0,30,true),B=bits(q,30,18,true);
    if(I(3)) n.a1=n.a2=0; else { if(I(1)) n.a1=A; if(I(2)) n.a2=q.reg[0]==2?d.a1:A; } if(I(6)) n.b1=n.b2=0; else { if(I(4)) n.b1=B; if(I(5)) n.b2=q.reg[1]==2?d.b1:B; }
    int64_t ea=q.reg[0]?d.a2:A,eb=q.reg[1]?d.b2:B; int64_t aa=ea&0x1ffffff; if(aa>>24) aa-=1<<25; if(I(8)) n.m=0; else if(I(7)) n.m=aa*eb; if(I(10)) n.p=0; else if(I(9)) n.p=dsum(i); }
  void set(int n,uint8_t x){ v[n]=x; }
  void comb(){ for(int i:order){ const Cell&q=c[i]; auto I=[&](int k){return v[q.in[k]];};
      switch(q.kind){ case 0:{unsigned a=0;for(size_t k=0;k<q.in.size();k++)a|=I(k)<<k; v[q.out[0]]=q.init[a];break;}
       case 1:{ uint8_t cy=I(0)|I(1); for(int k=0;k<4;k++){ uint8_t s=I(2+k); if(q.out[k]>1) v[q.out[k]]=s^cy; cy=s?cy:I(6+k); if(q.out[4+k]>1) v[q.out[4+k]]=cy; } break;}
       case 2: v[q.out[0]]=I(2)?I(1):I(0); break; case 3: v[q.out[0]]=I(0); break;
       case 5:{unsigned a=0,d=0;for(int k=0;k<6;k++){a|=I(k)<<k;d|=I(6+k)<<k;} if(q.out[0]>1) v[q.out[0]]=mem[i][a]; v[q.out[1]]=mem[i][d];break;}
       case 8:{ auto&b=bo[i]; for(int k=0;k<72;k++) if(q.out[k]>1) v[q.out[k]]=b[k]; break; }
       case 7:{ unsigned __int128 p=q.reg[3]?ds[i].p:dsum(i); for(size_t k=0;k<q.out.size();k++) if(q.out[k]>1) v[q.out[k]]=(uint8_t)(p>>k)&1; break; }
       case 6:{unsigned a=0;for(int k=0;k<8;k++)a|=I(k)<<k; v[q.out[0]]=mem[i][a];break;} }
      if(i==force) v[q.out[0]]=forceV==2?!v[q.out[0]]:forceV; } }
  void clock(){ std::vector<uint8_t> n(ffs.size()); for(size_t k=0;k<ffs.size();k++){ const Cell&q=c[ffs[k]]; n[k]=v[q.in[2]]?q.init[1]:v[q.in[1]]?v[q.in[0]]:v[q.out[0]]; }
    std::vector<Dsp> dn(dsps.size()); for(size_t k=0;k<dsps.size();k++) dclock(dsps[k],dn[k]);
    for(int i:brams){ const Cell&q=c[i]; auto&M=mem[i]; auto&b=bo[i]; std::vector<uint8_t> old=b; struct Wr{int a;uint8_t x;}; std::vector<Wr> wr;
      for(int p=0;p<2;p++){ int o=p*56; auto I=[&](int k){return v[q.in[o+k]];}; if(!I(55)) continue; int a=0; for(int k=0;k<15;k++) a|=I(k)<<k; bool we=I(51)|I(52)|I(53)|I(54);
        int rw=q.reg[p*3],ww=q.reg[p*3+1],md=q.reg[p*3+2]; auto geo=[&](int w,int&dw,int&pw,int&base){ dw=w>=9?w/9*8:w; pw=w>=9?w/9:0; base=dw?a/dw*dw:0; };
        int dw,pw,ba; if(rw&&!(we&&md==2)){ geo(rw,dw,pw,ba); for(int k=0;k<dw;k++) b[p*36+k]=M[ba+k]; for(int k=0;k<pw;k++) b[p*36+32+k]=M[32768+ba/8+k]; }
        if(ww&&we){ geo(ww,dw,pw,ba); for(int k=0;k<dw;k++) if(I(51+k/8)){ wr.push_back({ba+k,I(15+k)}); if(md==0&&rw==ww) b[p*36+k]=I(15+k);} for(int k=0;k<pw;k++) if(I(51+k)) wr.push_back({32768+ba/8+k,I(47+k)}); } }
      for(auto&x:wr) M[x.a]=x.x; }
    for(int i:rams){ const Cell&q=c[i]; int w=q.in.size()-1; if(v[q.in[w]]){unsigned a=0;for(int k=0;k<(q.kind==5?6:8);k++)a|=v[q.in[k]]<<k; mem[i][a]=v[q.in[w-1]];} }
    for(size_t k=0;k<ffs.size();k++) v[c[ffs[k]].out[0]]=n[k]; for(size_t k=0;k<dsps.size();k++) ds[dsps[k]]=dn[k]; } };
