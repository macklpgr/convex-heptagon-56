// lratc CNF PROOF : small checker for LRAT refutations, text or binary (cadical 3.1.1: 'a' id lits 0 hints 0, 'd' ids 0, numbers 2|x| + sign, 7 bits per byte).
// Independent of es7.py and of the program that shortened the certificates. Nothing is taken on trust:
//  * the CNF must have as many clauses as its header says; clause numbers of the proof must be larger than all earlier ones;
//  * every added clause is checked by itself: its literals are set to false, the hints are taken in order, each must be a known clause (CNF or already checked) that has no true literal and at most one open one; an open one becomes true; with none left the clause is proved;
//  * negative hints (RAT) are refused; deletions are ignored, which can't make a wrong proof pass, since a deleted clause was checked;
//  * success only at a checked empty clause. Output: "VERIFIED steps" and exit 0, otherwise a reason and exit 1.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
using namespace std; typedef long long ll;
[[noreturn]] void bad(const char*s,ll a=0){printf("REJECTED %s %lld\n",s,a);exit(1);}
vector<int> L; vector<size_t> S; vector<ll> id; /* clause k: L[S[k]..S[k+1]) */ vector<unsigned> at; // id -> k + 1, 0 = unknown
void known(ll i){if(i<=0||i>(ll)4e9)bad("clause number",i);if((size_t)i>=at.size())at.resize(max((size_t)i+1,at.size()*3/2+16),0);if(at[i])bad("number used twice",i);id.push_back(i);at[i]=id.size();}
int main(int c,char**v){if(c!=3)bad("usage");FILE*f=fopen(v[1],"rb");if(!f)bad("no CNF");static char b1[1<<20],b2[1<<20];setvbuf(f,b1,_IOFBF,1<<20);ll nv=-1,nc=-1;int ch;
  while((ch=getc(f))=='c'){while((ch=getc(f))!='\n')if(ch==EOF)bad("CNF ends");}if(ch!='p')bad("CNF header");if(fscanf(f," cnf %lld %lld",&nv,&nc)!=2||nv<1||nc<0)bad("CNF header");
  S.push_back(0);ll x;int r;ll n=0;while((r=fscanf(f,"%lld",&x))==1){if(x<-nv||x>nv)bad("literal outside the header",x);if(x)L.push_back((int)x);else{known(++n);S.push_back(L.size());}}if(r!=EOF)bad("CNF text");if(L.size()!=S.back())bad("CNF: last clause not closed");if(n!=nc)bad("CNF: number of clauses",n);fclose(f);
  f=fopen(v[2],"rb");if(!f)bad("no proof");setvbuf(f,b2,_IOFBF,1<<20);int first=getc(f);if(first==EOF)bad("empty proof");ungetc(first,f);bool bin=first=='a'||first=='d';ll last=n,steps=0;vector<char> val(2*nv+1,0);vector<int> C,set;vector<ll> H; // val[x+nv] = 1: x is true
  auto num=[&](ll&x)->bool{ // next number; false at the end of the file
    if(bin){unsigned long long u=0;int s=0,h;do{h=getc(f);if(h==EOF){if(s)bad("proof ends inside a number");return false;}if(s>56)bad("number too long");u|=(unsigned long long)(h&127)<<s;s+=7;}while(h&128);x=(u&1)?-(ll)(u>>1):(ll)(u>>1);return true;}
    int h=getc(f);while(h==' '||h=='\n'||h=='\r'||h=='\t')h=getc(f);if(h==EOF)return false;bool m=h=='-';if(m)h=getc(f);if(h<'0'||h>'9')bad("proof text",h);x=0;while(h>='0'&&h<='9'){if(x>(ll)4e17)bad("number too long");x=x*10+h-'0';h=getc(f);}if(h!=' '&&h!='\n'&&h!='\r'&&h!='\t'&&h!=EOF)bad("proof text",h);if(m)x=-x;return true;};
  auto need=[&](ll&x){if(!num(x))bad("proof ends inside a step");};
  while(true){ll i;bool del=false;if(bin){int h=getc(f);if(h==EOF)break;if(h=='d')del=true;else if(h!='a')bad("proof byte",h);if(!del)need(i);}else{if(!num(i))break;int h=getc(f);while(h==' ')h=getc(f);if(h=='d')del=true;else ungetc(h,f);}
    if(del){do need(x);while(x);continue;}
    C.clear();H.clear();for(need(x);x;need(x)){if(x<-nv||x>nv)bad("literal in step",i);C.push_back((int)x);}for(need(x);x;need(x)){if(x<0)bad("RAT hint in step",i);H.push_back(x);}if(i<=last)bad("step number not larger",i);
    set.clear();for(int l:C)if(!val[nv-l]){if(val[nv+l])bad("tautology in step",i);val[nv-l]=1;set.push_back(-l);}
    bool ok=false;for(ll h:H){if((size_t)h>=at.size()||!at[h])bad("unknown hint in step",i);size_t k=at[h]-1;int open=0;for(size_t j=S[k];j<S[k+1];j++){int l=L[j];if(val[nv-l])continue;if(val[nv+l])bad("hint is satisfied in step",i);if(open&&open!=l)bad("hint is not unit in step",i);open=l;}if(!open){ok=true;break;}val[nv+open]=1;set.push_back(open);}
    for(int l:set)val[nv+l]=0;if(!ok)bad("no contradiction in step",i);steps++;last=i;if(C.empty()){printf("VERIFIED %lld\n",steps);return 0;}
    known(i);L.insert(L.end(),C.begin(),C.end());S.push_back(L.size());}
  bad("no empty clause");}
