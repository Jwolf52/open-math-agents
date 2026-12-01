from math import gcd,log2,log
import bisect,sys
N=3200
p=[1]+[0]*N; pent=[];j=1
while j*(3*j-1)//2<=N:
    e=1 if j%2 else -1; pent+=[(j*(3*j-1)//2,e),(j*(3*j+1)//2,e)]; j+=1
for n in range(1,N+1):
    s=0
    for g,e in pent:
        if g>n: break
        s+=e*p[n-g]
    p[n]=s
def signed(c):
    L=[(0,0)]; f=1
    for x in c:
        L=[(v+(d-1)*x,m+d*f) for v,m in L for d in (0,1,2)]; f*=3
    return L
def dig(m,k):
    o=[]
    for _ in range(k): o.append(m%3-1); m//=3
    return o
def run(low,gb):
    pool=[p[k]+2 for k in range(1,N+1) if p[k]+2>=2**low and gcd(p[k]+2,35)==1]
    used=[];S=2**gb;sizes=[]
    while S<min(pool)//2:
        m=max(4,int((log2(min(pool))+1-log2(S))/log2(3))); hit=None
        while hit is None and m<=26:
            grp=[]
            for x in pool:
                if all(x%y for y in used+grp): grp.append(x)
                if len(grp)==m: break
            h=m//2
            A=signed(grp[:h]);B=sorted(signed(grp[h:]));bv=[t[0] for t in B]
            best=None
            for v,k in A:
                i=bisect.bisect_right(bv,S//2-v)
                if i<len(bv) and bv[i]+v<=S:
                    d=dig(k,h)+dig(B[i][1],m-h); c=sum(1 for q in d if q)
                    if best is None or c<best[0]: best=(c,bv[i]+v,d)
            if best: hit=best
            else: m+=1
        if hit is None: return low,gb,'stopped at S=2^%.1f'%log2(S),sizes
        sel=[x for x,q in zip(grp,hit[2]) if q]
        assert sum(x*q for x,q in zip(grp,hit[2]))==hit[1] and S//2<hit[1]<=S
        sizes.append(len(sel)); used+=sel; pool=[x for x in pool if x not in sel]; S+=hit[1]
    return low,gb,'ok',len(sizes),'coins',len(used),'largest 2^%.0f'%log2(max(used)),'budget %.0f'%sum(max(1,(low-gb-i)/log2(3)) for i in range(low-gb)),sizes
for low,gb in ((50,40),(60,44),(60,40),(70,50)):
    print(*run(low,gb),flush=True)
