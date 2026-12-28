// sym A.cnf : reversal (exchange of the two sides) maps the clauses without the chain helpers and counters to themselves?
#include <bits/stdc++.h>
using namespace std;typedef uint64_t U;U mx(U x){x^=x>>31;x*=0x9E3779B97F4A7C15ull;x^=x>>29;x*=0xBF58476D1CE4E5B9ull;return x^x>>32;}
int main(int c,char**v){vector<long>k;long x;FILE*q=fopen((string(v[1])+".key").c_str(),"rb");while(fread(&x,8,1,q)==1)k.push_back(x);fclose(q);
 auto R=[](long i){return (i+20)%40;};vector<long>m(k.size());vector<int>fam(k.size());
 for(size_t t=2;t<k.size();t++){long z=k[t],l=z&63,kk=z>>6&63,j=z>>12&63,i=z>>18&63,s=z>>24;fam[t]=s;auto P=[&](long a,long b,long d,long e,long f){return (((a*64+b)*64+d)*64+e)*64+f;};
  if(s==1)z=P(1,R(i),0,0,0);else if(s==2)z=P(2,R(j),R(i),0,0);else if(s==3){long a[3]={R(i),R(j),R(kk)};sort(a,a+3);z=P(3,a[0],a[1],a[2],0);}else if(s>=4&&s<8){long f=s-4;f^=2;z=P(4+f,R(j),R(i),kk,0);}else if(s==8)z=P(8,R(i),R(j),kk,0);m[t]=z;}
 map<int,long>cnt;unordered_multiset<U>A,B;FILE*f=fopen(v[1],"r");static char b[1<<16];fgets(b,sizeof b,f);long n=0,sk=0;while(fgets(b,sizeof b,f)){char*e;U ha=0,hb=0;bool bad=0;for(char*s=b;(x=strtol(s,&e,10));s=e){long a=labs(x);if(a==1){ha+=mx(5+(x<0));hb+=mx(5+(x<0));continue;}if(fam[a]>8){bad=1;cnt[fam[a]]++;}ha+=mx(k[a]*2+(x<0)+7);hb+=mx(m[a]*2+(x<0)+7);}if(bad){sk++;continue;}n++;A.insert(ha);B.insert(hb);}
 printf("clauses compared %ld, skipped (chain helpers, counters) %ld, sets equal: %d\n",n,sk,A==B);long d=0;for(U h:A)if(!B.count(h))d++;printf("not matched %ld\n",d);}
