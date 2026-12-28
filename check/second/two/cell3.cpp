// Two-sided cell (p,z;c), own encoding on the pattern of w46.cpp, written from the statement, not from the program of the first computation.
// Slots 0..19: names that end no five-chain, by END label (f1>=f2>=f3 in 0..3, f_a>=b iff some incoming edge has cap rank>=a and cup rank>=b). 20..39: names that begin none, by START label. 40..: c middle names of cup colour, in their order:
// no five-cap ends or begins there; no four-cap from a begin-none or middle name to a middle name, none from a middle name to an end-none or middle name.
// Option CAP k: k further middle names of cap colour after the cup ones (kind 3), the mirror rules (cups and caps exchanged).
// usage: cell OUT p z c [NOC|PLANT] [CAP k]    at least p and z names used.  Everywhere: four-point packets, no six-chain, no five-chain and four-chain of opposite colours with common ends.
// PLANT: cell OUT 0 0 c PLANT  leaves the counts out.
#include <bits/stdc++.h>
using namespace std;typedef vector<int> V;const int T=1,F=-1,M=60;int nv=1;long nc=0;FILE*out;string B;
vector<long> KY(2,0);int fr(long s=0,long i=0,long j=0,long k=0,long l=0){KY.push_back(((((s*64+i)*64+j)*64+k)*64)+l);return ++nv;}
void cl(const V&c){for(int l:c)if(l==T)return;for(int l:c)if(l!=F){B+=to_string(l);B+=' ';}B+="0\n";nc++;if(B.size()>1<<24){fwrite(B.data(),1,B.size(),out);B.clear();}}
int n,occ[M],lt[M][M],r[2][2][M][M][7],s3[M][M][M],c4[2][M][M][M],sp[2][M][M];vector<array<int,3>>S; // r[side: 0 ending,1 beginning][0 cup,1 cap]
int main(int ac,char**av){out=fopen(av[1],"w");int p=atoi(av[2]),z=atoi(av[3]),c=atoi(av[4]);fprintf(out,"p cnf %12d %12ld\n",0,0L);B="1 0\n";nc=1;int c2=0;bool wit=false,noc=false,plant=false;for(int i=5;i<ac;i++){string t=av[i];if(t=="NOC")noc=true;else if(t=="PLANT")plant=true;else if(t=="WIT")wit=true;else if(t=="CAP")c2=atoi(av[++i]);}n=40+c+c2;
 for(int a=0;a<4;a++)for(int b=0;b<=a;b++)for(int d=0;d<=b;d++)S.push_back({a,b,d});stable_sort(S.begin(),S.end(),[](auto&a,auto&b){return a[0]+a[1]+a[2]<b[0]+b[1]+b[2];});
 auto K=[&](int i){return i<20?0:i<40?1:i<40+c?2:3;};auto lab=[&](int i)->array<int,3>&{return S[i%20];};
 for(int i=0;i<n;i++)occ[i]=(i>=40||i%20<2)?T:fr(1,i); // 000 and 100 on both sides: the first two and last two names
 // may the edge x->y (x nearer to the outside) join two names of one side: some pair in the label of y, not in that of x, at most one above the best of x
 auto can=[&](const array<int,3>&x,const array<int,3>&y){int caps=(x[0]>0)+(x[1]>0)+(x[2]>0);for(int a=1;a<4;a++)for(int b=1;b<4;b++)if(y[a-1]>=b&&x[a-1]<b&&b<=x[0]+1&&a<=caps+1)return true;return false;};
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){int&v=lt[i][j];v=F;if(i==j)continue;int a=K(i),b=K(j);if(a>=2&&a==b){v=i<j?T:F;continue;}if(j==0||i==20)continue;if(a==0&&b==0&&!can(lab(i),lab(j)))continue;if(a==1&&b==1&&!can(lab(j),lab(i)))continue;v=0;}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(lt[i][j]==0)lt[i][j]=(lt[j][i]==F&&occ[i]==T&&occ[j]==T)?T:fr(2,i,j);
 auto ok=[&](int i,int j){return lt[i][j]!=F;};auto ok3=[&](int i,int j,int k){return i!=k&&i!=j&&j!=k&&ok(i,j)&&ok(j,k)&&ok(i,k);};
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){if(ok(i,j)){cl({-lt[i][j],occ[i]});cl({-lt[i][j],occ[j]});if(ok(j,i))cl({-lt[i][j],-lt[j][i]});for(int k=0;k<n;k++)if(k!=i&&k!=j&&ok(j,k))cl({-lt[i][j],-lt[j][k],lt[i][k]});}if(i<j)cl({-occ[i],-occ[j],lt[i][j],lt[j][i]});}
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){int v=fr(3,i,j,k);s3[i][j][k]=s3[i][k][j]=s3[j][i][k]=s3[j][k][i]=s3[k][i][j]=s3[k][j][i]=v;}
 for(int q=0;q<2;q++)for(int u=0;u<2;u++)for(int i=0;i<n;i++)for(int j=0;j<n;j++){int*x=r[q][u][i][j];fill(x,x+7,F);if(!ok(i,j))continue;int e=q?i:j,top=(K(e)==q||(K(e)==2&&u)||(K(e)==3&&!u))?3:4;x[0]=x[1]=lt[i][j];for(int k=2;k<=top;k++){x[k]=fr(4+2*q+u,i,j,k);cl({-x[k],x[k-1]});}}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(ok(i,j))for(int u=0;u<2;u++)for(int k=2;k<5;k++)cl({-r[0][u][i][j][k],-r[1][u][i][j][6-k]});
 for(int v=0;v<40;v++){int q=K(v);auto&f=lab(v);auto E=[&](bool in,int x){return in==(q==0)?make_pair(x,v):make_pair(v,x);};
  for(int x=0;x<n;x++)if(x!=v){auto[a,b]=E(true,x);if(ok(a,b))for(int k=1;k<4;k++)cl({-r[q][1][a][b][k],-r[q][0][a][b][f[k-1]+1]});
   auto[g,h]=E(false,x);if(ok(g,h))for(int k=1;k<4;k++)if(f[k-1])cl({-lt[g][h],r[q][1][g][h][k+1],r[q][0][g][h][f[k-1]+1]});}
  for(int k=1;k<4;k++){int b=f[k-1];if(!b||(k<3&&f[k]==b))continue;V w{-occ[v]};for(int x=0;x<n;x++)if(x!=v){auto[g,h]=E(true,x);int y=ok(g,h)?r[q][1][g][h][k]:F,u=ok(g,h)?r[q][0][g][h][b]:F;if(y==F||u==F)continue;int t=fr(8,v,x,k);cl({-t,y});cl({-t,u});w.push_back(t);}cl(w);}}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)if(ok3(i,j,k))for(int u=0;u<2;u++){int t=u?-s3[i][j][k]:s3[i][j][k];auto&I=r[0][u];auto&O=r[1][u];for(int q=1;q<5;q++){cl({-t,-I[i][j][q],-lt[j][k],I[j][k][q+1]});cl({-t,-O[j][k][q],-lt[i][j],O[i][j][q+1]});
   if(q>1){cl({-t,-I[i][j][q],-lt[j][k],I[i][k][q]});cl({t,-lt[i][j],-lt[j][k],-I[i][k][q],I[i][j][q]});cl({-t,-O[j][k][q],-lt[i][j],O[i][k][q]});cl({t,-lt[i][j],-lt[j][k],-O[i][k][q],O[j][k][q]});}}}
 for(int i=0;i<n;i++)for(int k=0;k<n;k++)if(ok(i,k))for(int u=0;u<2;u++)sp[u][i][k]=(K(i)!=(u?2:3)&&K(k)!=(u?2:3)&&K(i)!=1&&K(k)!=0)?fr(9+u,i,k):F; // a five-chain from i to k
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)if(ok3(i,j,k))for(int u=0;u<2;u++){int&a=c4[u][i][j][k];a=F;int me=u?2:3;if((K(k)==me&&(K(i)==1||K(i)==me))||(K(i)==me&&(K(k)==0||K(k)==me)))continue;if(r[0][u][j][k][3]==F||r[1][u][i][j][2]==F)continue;a=fr(11+u,i,j,k);cl({-a,r[0][u][j][k][3]});if(sp[1-u][i][k]!=F)cl({-a,-sp[1-u][i][k]});}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)if(ok3(i,j,k))for(int l=0;l<n;l++)if(l!=i&&l!=j&&ok(k,l)&&ok3(i,k,l)&&ok(j,l)){
   int q[4]={s3[i][j][k],s3[i][j][l],s3[i][k][l],s3[j][k][l]};for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)for(int e=b+1;e<4;e++)for(int u:{1,-1})cl({-lt[i][j],-lt[j][k],-lt[k][l],-u*q[a],u*q[b],-u*q[e]});
   for(int u=0;u<2;u++){int w=u?-1:1;cl({-lt[i][j],-lt[j][k],-lt[k][l],-w*s3[i][j][k],-w*s3[j][k][l],c4[u][i][k][l]});if(c4[u][i][j][k]!=F)cl({-c4[u][i][j][k],-lt[k][l],-w*s3[j][k][l],sp[u][i][l]});}}
 if(wit)for(int v=40;v<n;v++){V a,b;int u=K(v)-2;for(int x=0;x<n;x++)if(x!=v){if(ok(x,v)&&r[0][u][x][v][4]!=F)a.push_back(r[0][u][x][v][4]);if(ok(v,x)&&r[1][u][v][x][4]!=F)b.push_back(r[1][u][v][x][4]);}cl(a);cl(b);} // WIT: every middle name ends and begins a five-chain of its colour (whole Q only)
 long body=nc;if(0)puts("");auto atl=[&](int a,int k){vector<V> t(21,V(k+1,F));for(auto&y:t)y[0]=T;for(int i=0;i<20;i++)for(int j=1;j<=k&&j<=i+1;j++){int v=t[i+1][j]=fr(13,a,i,j);cl({-v,t[i][j],occ[a+i]});cl({-v,t[i][j],t[i][j-1]});}cl({t[20][k]});};
 if(!plant){if(!noc){atl(0,p);atl(20,z);}for(int s=0;s<2;s++)cl({occ[20*s+2],occ[20*s+3]});} // third name 110 or 200
 fwrite(B.data(),1,B.size(),out);rewind(out);fprintf(out,"p cnf %12d %12ld\n",nv,nc);fclose(out);printf("names %d vars %d clauses %ld body %ld\n",n,nv,nc,body);
 FILE*q=fopen((string(av[1])+".map").c_str(),"w");for(int i=0;i<n;i++){if(i<40)fprintf(q,"occ %d %c%d%d%d\n",occ[i],i<20?'U':'Z',S[i%20][0],S[i%20][1],S[i%20][2]);else fprintf(q,"occ 1 %c%d\n",i<40+c?'M':'N',i-40);}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(ok(i,j))fprintf(q,"lt %d %d %d\n",lt[i][j],i,j);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)fprintf(q,"s %d %d %d %d\n",s3[i][j][k],i,j,k);fclose(q);q=fopen((string(av[1])+".key").c_str(),"wb");fwrite(KY.data(),8,KY.size(),q);fclose(q);}