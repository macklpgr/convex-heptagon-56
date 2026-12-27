// one BASE.cnf : persistent worker. stdin lines "NAME POOLFILE LIMIT u1 u2 ..". Grows a subset of the clauses of BASE for the units, one incremental solve, proof kept in memory.
// On UNSAT writes NAME.cnf (only the cited clauses, in the order of BASE, then the cited units) and NAME.lrat (only the needed steps), NAME.ids (clause numbers of BASE); prints a status line.
#include "../../../tools/cadical/src/cadical.hpp"
#include "../../../tools/cadical/src/tracer.hpp"
#include <bits/stdc++.h>
using namespace std;typedef int64_t I;
struct Tr:CaDiCaL::Tracer{unordered_map<I,long>orig;vector<I>id;vector<size_t>pc,pa;vector<int>C;vector<I>A;unordered_map<I,size_t>at;I empty=0;long next=0;bool rat=false;
 void add_original_clause(I i,bool,const vector<int>&c,bool r)override{if(!r)orig[i]=next;}
 void add_derived_clause(I i,bool,int w,const vector<int>&c,const vector<I>&a)override{if(w)rat=true;at[i]=id.size();id.push_back(i);pc.push_back(C.size());pa.push_back(A.size());C.insert(C.end(),c.begin(),c.end());A.insert(A.end(),a.begin(),a.end());if(c.empty()&&!empty)empty=i;}
};
struct Tm:CaDiCaL::Terminator{double end;Tr*t;bool terminate()override{return clock()/(double)CLOCKS_PER_SEC>end||t->A.size()>250000000;}};
int main(int c,char**v){FILE*f=fopen(v[1],"r");vector<int>L;vector<long>S;long V,M;if(fscanf(f,"p cnf %ld %ld",&V,&M)!=2)return 1;L.reserve(48000000);S.reserve(M+1);S.push_back(0);
 {string b(1<<26,0);long cur=0;int sg=1;bool in=false;size_t k;while((k=fread(&b[0],1,b.size(),f))>0)for(size_t i=0;i<k;i++){char ch=b[i];if(ch=='-')sg=-1;else if(ch>='0'&&ch<='9'){cur=cur*10+ch-'0';in=true;}else if(in){if(cur)L.push_back(sg*(int)cur);else S.push_back(L.size());cur=0;sg=1;in=false;}}}
 if((long)S.size()!=M+1)return 1;string line;mt19937 g(1);size_t cap=getenv("CAP")?atoi(getenv("CAP")):4000;const char*cfg=getenv("CFG");
 while(getline(cin,line)){stringstream q(line);string nm,pf;double lim;q>>nm>>pf>>lim;vector<int>U;int x;while(q>>x)U.push_back(x);double t0=clock()/(double)CLOCKS_PER_SEC;vector<char>in(M,0);{ifstream p(pf);long i;while(p>>i)if(i>=1&&i<=M)in[i-1]=1;}
  int r=0,it=0;long n0=0,n=0;{CaDiCaL::Solver s;Tr T;if(cfg&&*cfg)s.configure(cfg);s.set("quiet",1);s.set("seed",17);s.set("factor",0);s.connect_proof_tracer(&T,true);Tm tm;tm.end=t0+lim;tm.t=&T;s.connect_terminator(&tm);
  auto put=[&](long i){T.next=i+1;for(long k=S[i];k<S[i+1];k++)s.add(L[k]);s.add(0);};
  for(size_t i=0;i<U.size();i++){T.next=-(long)i-1;s.add(U[i]);s.add(0);}for(long i=0;i<M;i++)if(in[i]){put(i);n0++;}n=n0;vector<char>val(V+1);
  for(;;it++){r=s.solve();if(r!=10)break;for(int k=1;k<=V;k++)val[k]=k<=s.vars()?s.val(k)>0:0;vector<long>bad;for(long i=0;i<M;i++){bool ok=false;for(long k=S[i];k<S[i+1]&&!ok;k++){int l=L[k];ok=l>0?val[l]:!val[-l];}if(!ok)bad.push_back(i);}
   if(bad.empty())break;if(bad.size()>cap){shuffle(bad.begin(),bad.end(),g);bad.resize(cap);}for(long i:bad){in[i]=1;put(i);n++;}}
  string st=r==20?"UNSAT":r==10?"SAT-FULL":"none";long steps=0,cor=0;
  if(r==20){if(!T.empty){st="noempty";}else{vector<char>need(T.id.size(),0);set<long>oc;set<long>uc;need[T.at[T.empty]]=1;bool good=true;for(size_t k=T.id.size();k--;)if(need[k]){steps++;size_t e=k+1<T.pa.size()?T.pa[k+1]:T.A.size();for(size_t j=T.pa[k];j<e;j++){I a=T.A[j];auto d=T.at.find(a);if(d!=T.at.end())need[d->second]=1;else{auto o=T.orig.find(a);if(o==T.orig.end()){good=false;continue;}if(o->second>0)oc.insert(o->second);else uc.insert(-o->second);}}}
    if(!good)st="lostid";cor=oc.size();unordered_map<long,long>num;FILE*o=fopen((nm+".cnf").c_str(),"w");fprintf(o,"p cnf %ld %zu\n",V,oc.size()+uc.size());long m=0;for(long i:oc){num[i]=++m;for(long k=S[i-1];k<S[i];k++)fprintf(o,"%d ",L[k]);fputs("0\n",o);}for(long i:uc){num[-i]=++m;fprintf(o,"%d 0\n",U[i-1]);}fclose(o);
    o=fopen((nm+".ids").c_str(),"w");for(long i:oc)fprintf(o,"%ld\n",i);fclose(o);vector<long>nn(T.id.size());o=fopen((nm+".lrat").c_str(),"w");for(size_t k=0;k<T.id.size();k++)if(need[k]){nn[k]=++m;fprintf(o,"%ld ",m);size_t e=k+1<T.pc.size()?T.pc[k+1]:T.C.size();for(size_t j=T.pc[k];j<e;j++)fprintf(o,"%d ",T.C[j]);fputs("0 ",o);e=k+1<T.pa.size()?T.pa[k+1]:T.A.size();for(size_t j=T.pa[k];j<e;j++){auto d=T.at.find(T.A[j]);fprintf(o,"%ld ",d!=T.at.end()?nn[d->second]:num[T.orig[T.A[j]]]);}fputs("0\n",o);if(T.id[k]==T.empty)break;}fclose(o);
    st+=" u";for(long i:uc)st+=","+to_string(U[i-1]);}}
  printf("%s %s steps %ld core %ld start %ld end %ld rounds %d rat %d time %.1f\n",nm.c_str(),st.c_str(),steps,cor,n0,n,it,(int)T.rat,clock()/(double)CLOCKS_PER_SEC-t0);fflush(stdout);s.disconnect_terminator();s.disconnect_proof_tracer(&T);}
 }}
