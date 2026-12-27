// The checker that was used on the rented machines, unchanged below this line. It is much faster than es7.py and is not proved correct.
//   c++ -std=c++17 -O2 chk.cpp -o chk
// chk CNF PROOF : replays a text LRAT refutation. PROOF may be a pipe, so the proof never has to be stored.
// Every added clause must follow by unit propagation along its positive hints, in order; each hint must be a clause already known (CNF or checked),
// not satisfied, and unit or empty at its turn. RAT (negative) hints are refused. Deletions are ignored (a deleted clause was checked too).
// Success only at a checked empty clause. The SHA-256 of both files is taken from the very bytes that were read (the proof to its end).
// Output, exit 0: OK <additions> <cnf sha256> <proof sha256> <peak KB>;  otherwise "BAD <reason>", exit 1.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <memory>
#include <sys/resource.h>
#include <fcntl.h>
#include <unistd.h>
#ifndef O_BINARY
#define O_BINARY 0
#endif
typedef long long ll;
[[noreturn]] static void bad(const char*s,ll a=0){printf("BAD %s %lld\n",s,a);fflush(stdout);_exit(1);}
struct Sha{ uint32_t h[8]={0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};uint64_t n=0;unsigned char b[64];
  static uint32_t r(uint32_t x,int k){return x>>k|x<<(32-k);}
  void blk(const unsigned char*p){static const uint32_t K[64]={0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
    uint32_t w[64],a[8];for(int i=0;i<16;i++)w[i]=(uint32_t)p[4*i]<<24|p[4*i+1]<<16|p[4*i+2]<<8|p[4*i+3];
    for(int i=16;i<64;i++)w[i]=w[i-16]+w[i-7]+(r(w[i-15],7)^r(w[i-15],18)^w[i-15]>>3)+(r(w[i-2],17)^r(w[i-2],19)^w[i-2]>>10);
    memcpy(a,h,32);for(int i=0;i<64;i++){uint32_t t=a[7]+(r(a[4],6)^r(a[4],11)^r(a[4],25))+((a[4]&a[5])^(~a[4]&a[6]))+K[i]+w[i],u=(r(a[0],2)^r(a[0],13)^r(a[0],22))+((a[0]&a[1])^(a[0]&a[2])^(a[1]&a[2]));
      a[7]=a[6];a[6]=a[5];a[5]=a[4];a[4]=a[3]+t;a[3]=a[2];a[2]=a[1];a[1]=a[0];a[0]=t+u;}for(int i=0;i<8;i++)h[i]+=a[i];}
  void add(const unsigned char*p,size_t m){size_t f=n&63;n+=m;if(f){size_t k=64-f<m?64-f:m;memcpy(b+f,p,k);p+=k;m-=k;if(f+k<64)return;blk(b);}for(;m>=64;p+=64,m-=64)blk(p);memcpy(b,p,m);}
  void hex(char*o){uint64_t m=n*8;unsigned char z[72]={0x80};size_t f=n&63,k=(f<56?56:120)-f;for(int i=0;i<8;i++)z[k+i]=m>>(56-8*i);add(z,k+8);for(int i=0;i<8;i++)sprintf(o+8*i,"%08x",h[i]);}};
struct In{ int fd;Sha s;std::vector<unsigned char> b;size_t p=0,e=0;bool end=false;
  In(const char*f):b(1<<20){fd=open(f,O_RDONLY|O_BINARY);if(fd<0)bad("cannot open");}
  bool fill(){if(end)return false;ssize_t k=read(fd,b.data(),b.size());if(k<0)bad("read error");if(k==0){end=true;return false;}s.add(b.data(),k);p=0;e=k;return true;}
  int get(){if(p==e&&!fill())return -1;return b[p++];}
  int peek(){if(p==e&&!fill())return -1;return b[p];}
  static bool sp(int c){return c==' '||c=='\n'||c=='\t'||c=='\r';}
  bool num(ll&x){int c=get();while(sp(c))c=get();if(c<0)return false;bool m=c=='-';if(m)c=get();if(c<'0'||c>'9')bad("not a number, byte",c);x=0;while(c>='0'&&c<='9'){x=x*10+c-'0';if(x>(ll)1e15)bad("number too large");c=get();}if(c>=0&&!sp(c))bad("junk after number, byte",c);if(m)x=-x;return true;}
  void rest(){while(fill());} };
// clause store: blocks of 1M ints, a clause never crosses a block border
struct Ref{int*p;int n;}; static std::vector<Ref> cl; /* by number, p==0: unknown */ static int*blk=0;static size_t bu=0,bs=0;
static void put(ll id,const std::vector<int>&c){if(id<=0||id>(ll)2e9)bad("clause number",id);if((size_t)id>=cl.size())cl.resize(id+1+cl.size()/4,Ref{0,0});if(cl[id].p)bad("clause number used twice",id);
  size_t k=c.size()?c.size():1;if(bu+k>bs){bs=k>(1u<<20)?k:(1u<<20);blk=(int*)malloc(bs*4);if(!blk)bad("out of memory");bu=0;}memcpy(blk+bu,c.data(),c.size()*4);cl[id]=Ref{blk+bu,(int)c.size()};bu+=k;}
int main(int ac,char**av){ if(ac!=3)bad("usage"); ll nv,nc,x,id=0;std::vector<int> c; char hc[65],hp[65];
  {In f(av[1]);const char*w="p cnf ";for(const char*q=w;*q;q++)if(f.get()!=*q)bad("CNF header");if(!f.num(nv)||!f.num(nc)||nv<1||nv>100000000||nc<0)bad("CNF header");
    while(f.num(x)){if(x>nv||x<-nv)bad("CNF literal",x);if(x)c.push_back((int)x);else{put(++id,c);c.clear();}}if(c.size())bad("CNF: open clause at the end");if(id!=nc)bad("CNF: number of clauses",id);f.s.hex(hc);close(f.fd);}
  std::vector<signed char> V(2*nv+1,0);signed char*val=V.data()+nv; /* val[l]: 1 true, -1 false */ std::vector<int> tr;std::vector<ll> hi; ll last=nc,adds=0;bool done=false; In f(av[2]);
  auto set=[&](int l){val[l]=1;val[-l]=-1;tr.push_back(l);}; auto need=[&](ll&y){if(!f.num(y))bad("proof cut off");};
  while(!done&&f.num(x)){ id=x; while(f.peek()==' ')f.get(); if(f.peek()=='d'){f.get();do need(x);while(x);continue;}
    if(id<=last)bad("step number not increasing",id); c.clear();hi.clear(); for(need(x);x;need(x)){if(x>nv||x<-nv)bad("literal in step",id);c.push_back((int)x);} for(need(x);x;need(x)){if(x<0)bad("negative hint in step",id);hi.push_back(x);}
    for(int l:c){if(val[l]==1)bad("tautology in step",id);if(!val[l])set(-l);}
    bool ok=false; for(ll h:hi){ if(h>=(ll)cl.size()||!cl[h].p)bad("unknown hint in step",id); Ref r=cl[h];int u=0;
      for(int i=0;i<r.n;i++){int l=r.p[i];if(val[l]==-1)continue;if(val[l]==1)bad("satisfied hint in step",id);if(u&&u!=l)bad("hint not unit in step",id);u=l;}
      if(!u){ok=true;break;} set(u);}
    for(int l:tr)val[l]=val[-l]=0; tr.clear(); if(!ok)bad("no conflict in step",id); adds++; last=id; if(c.empty())done=true; else put(id,c); }
  if(!done)bad("empty clause not reached",adds); f.rest(); f.s.hex(hp); struct rusage u;getrusage(RUSAGE_SELF,&u);ll kb=u.ru_maxrss;
#ifdef __APPLE__
  kb/=1024;
#endif
  printf("OK %lld %s %s %lld\n",adds,hc,hp,kb);return 0;}
