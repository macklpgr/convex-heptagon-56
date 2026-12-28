// ledcov.cpp : reads led.tsv only. Counts pairs (4 unused U labels of 18, 4 unused Z labels of 18) closed by a row or by its transpose. Plain loops, no use of pair.py.
#include <bits/stdc++.h>
using namespace std;int main(int c,char**v){vector<string>N;for(int i=0;i<4;i++)for(int j=0;j<=i;j++)for(int k=0;k<=j;k++){string s{char(48+i),char(48+j),char(48+k)};if(s!="000"&&s!="100")N.push_back(s);}
 auto id=[&](string s){int o=s[0]=='Z'?18:0;auto p=find(N.begin(),N.end(),s.substr(1));if(p==N.end()||(s[0]!='U'&&s[0]!='Z'))abort();return o+int(p-N.begin());};
 struct R{unsigned long m,u;};vector<R>r;ifstream f(v[1]);string l;getline(f,l);while(getline(f,l)){vector<string>t;string x;stringstream q(l);while(getline(q,x,'\t'))t.push_back(x);R a{0,0};for(int z=0;z<2;z++){stringstream w(t[1+z]);while(getline(w,x,','))(z?a.u:a.m)|=1ul<<id(x);}if(a.m&a.u)abort();r.push_back(a);}
 const unsigned long F=(1ul<<18)-1;size_t n=r.size();for(size_t i=0;i<n;i++)r.push_back({r[i].m>>18|(r[i].m&F)<<18,r[i].u>>18|(r[i].u&F)<<18});
 vector<unsigned long>S;for(unsigned long m=0;m<=F;m++)if(__builtin_popcountl(m)==4)S.push_back(m);long tot=0,op=0,op2=0,t2=0;const unsigned long a=1ul|2ul;/*110,200*/
 for(auto x:S)for(auto y:S){unsigned long m=x|y<<18;bool ok=0;for(auto&q:r)if((q.m&~m)==0&&(q.u&m)==0){ok=1;break;}tot++;op+=!ok;if((x&a)!=a&&(y&a)!=a){t2++;op2+=!ok;}}
 printf("rows %zu, pairs %ld, open %ld; without 110 and 200 both unused on a side: %ld, open %ld\n",n,tot,op,t2,op2);}
