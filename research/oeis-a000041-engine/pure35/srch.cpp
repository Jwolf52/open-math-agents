#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef unsigned __int128 U; typedef __int128 I; typedef uint64_t u64;
static U rd(){string s;cin>>s;U x=0;for(char c:s)x=x*10+(c-'0');return x;}
struct E{U s;u64 m;}; // m: mask
int main(){ifstream f("base.txt");cin.rdbuf(f.rdbuf());int n;cin>>n;U tgt=rd();vector<U>w(n);for(auto&x:w)x=rd();
 int L=22,R=n-L;vector<U> r(w.begin()+L,w.end());u64 SL=0;for(int i=0;i<L;i++)SL+=(u64)w[i];
 fprintf(stderr,"n %d R %d SL %lu\n",n,R,SL);
 const u64 LEN=(1ull<<28)+1; u64 nw=SL/64+2;vector<u64>B(nw+2,0);B[0]=1;for(int i=0;i<L;i++){u64 q=(u64)w[i]/64,k=(u64)w[i]%64;for(long j=nw-1;j>=(long)q;j--){u64 x=B[j-q]<<k;if(k&&j-(long)q>=1)x|=B[j-q-1]>>(64-k);B[j]|=x;}}
 u64 pc=0;for(u64 x:B)pc+=__builtin_popcountll(x);fprintf(stderr,"left distinct %lu density %.4f\n",pc,pc/(double)SL);
 vector<u64>O(LEN/64+1,0);
 // interleaved groups, so each has spread scales
 vector<int>g[4];mt19937_64 rng(12345);
 set<pair<u64,u64>>seen;vector<array<u64,2>>cert; u64 covered=0; FILE*out=fopen("cert.txt","w");
 for(int run=0;run<400;run++){
  vector<int>perm(R);iota(perm.begin(),perm.end(),0);shuffle(perm.begin(),perm.end(),rng);
  vector<E>V[4];for(int t=0;t<4;t++){vector<int>G;for(int i=t;i<R;i+=4)G.push_back(perm[i]);int k=G.size();V[t].resize(1u<<k);V[t][0]={0,0};for(u64 a=1;a<(1u<<k);a++){int b=__builtin_ctzll(a);u64 pa=a&(a-1);V[t][a].s=V[t][pa].s+r[G[b]];V[t][a].m=a;}sort(V[t].begin(),V[t].end(),[](const E&x,const E&y){return x.s<y.s;});g[t]=G;}
  U T=tgt, want_lo=T-SL; // shifts in [tgt-SL, tgt+2^28]
  U half=0;for(int t=0;t<2;t++)half+=V[t].back().s;
  U wid=((U)1)<<65; U c1=half/2+(((U)rng())<<10)%(half/16);
  struct P{U s;uint32_t a,b;};
  auto pairs=[&](vector<E>&X,vector<E>&Y,U lo,U hi){vector<P>o;
   #pragma omp parallel
   {vector<P>l;
   #pragma omp for schedule(dynamic,1024)
   for(size_t i=0;i<X.size();i++){U xs=X[i].s;if(xs>hi)continue;U a=lo>xs?lo-xs:0,b=hi-xs;auto it=lower_bound(Y.begin(),Y.end(),a,[](const E&e,U v){return e.s<v;});for(;it!=Y.end()&&it->s<=b;++it)l.push_back({xs+it->s,(uint32_t)X[i].m,(uint32_t)it->m});}
   #pragma omp critical
   o.insert(o.end(),l.begin(),l.end());}
   return o;};
  auto A=pairs(V[0],V[1],c1,c1+wid);if(T<c1+wid)continue;U d1=want_lo-c1-wid,d2=T+LEN-c1;auto D=pairs(V[2],V[3],d1,d2);
  sort(D.begin(),D.end(),[](const P&x,const P&y){return x.s<y.s;});
  long hits=0,kept=0;
  for(auto&a:A){U lo=want_lo-a.s,hi=T+LEN-1-a.s;auto it=lower_bound(D.begin(),D.end(),lo,[](const P&e,U v){return e.s<v;});for(;it!=D.end()&&it->s<=hi;++it){hits++;
    U s=a.s+it->s; I d=(I)s-(I)T; // bit i of O <- B bit (i-d)
    // masks in original order
    u64 m0=0,m1=0;auto put=[&](int t,u64 m){for(size_t i=0;i<g[t].size();i++)if(m>>i&1){int j=g[t][i];if(j<64)m0|=1ull<<j;else m1|=1ull<<(j-64);}};
    put(0,a.a);put(1,a.b);put(2,it->a);put(3,it->b);
    if(!seen.insert({m0,m1}).second)continue;
    long dd=(long)d;u64 gain=0;
    #pragma omp parallel for reduction(+:gain)
    for(long j=0;j<(long)O.size();j++){long bit=j*64-dd;u64 x=0;long q=bit>>6;int k=bit&63;if(q>=0&&q<(long)nw)x=B[q]>>k;if(k&&q+1>=0&&q+1<(long)nw)x|=B[q+1]<<(64-k);if(j==(long)O.size()-1)x&=(LEN%64)?((1ull<<(LEN%64))-1):0;u64 nx=x&~O[j];if(nx){gain+=__builtin_popcountll(nx);O[j]|=nx;}}
    if(gain){covered+=gain;kept++;fprintf(out,"%lu %lu %lu\n",m0,m1,gain);}
    if(covered==LEN)goto done; if(hits>4000)break;}
    if(hits>4000)break;}
  fprintf(stderr,"run %d A %zu D %zu hits %ld kept %ld total %zu uncovered %lu\n",run,A.size(),D.size(),hits,kept,seen.size(),LEN-covered);
 }
 done:fclose(out);fprintf(stderr,"covered %lu of %lu with %zu tried\n",covered,LEN,seen.size());}
