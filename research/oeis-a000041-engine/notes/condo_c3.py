# CondO data test: in each size group j (golden blocks 2^j..2^(j+1)-1), the largest gcd of two different
# allowed coins, and the number of pairs with gcd > 2^(C(j+1)) for C = 2, 3, 5.
# Allowed sets: "frozen" = p(n)+2 divisible by 5 or 7 and by no core coin; "late" = n = 35m+19.
import json, sys, time, math

from math import gcd
mpz=int
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 80000
t=time.time()
p=[mpz(0)]*(NMAX+1); p[0]=mpz(1)
pent=[]
k=1
while True:
    g1=k*(3*k-1)//2
    if g1>NMAX: break
    pent.append((g1,1 if k%2 else -1)); g2=k*(3*k+1)//2
    if g2<=NMAX: pent.append((g2,1 if k%2 else -1))
    k+=1
pent.sort()
for n in range(1,NMAX+1):
    s=mpz(0)
    for g,sg in pent:
        if g>n: break
        if sg>0: s+=p[n-g]
        else: s-=p[n-g]
    p[n]=s
print('p computed',round(time.time()-t),'s',flush=True)
d=json.load(open(sys.argv[2]))
idx=set(d['base'])
for s in d['steps']: idx|=set(s)
core=[p[i]+2 for i in sorted(idx)]
g=p[8208]+2
# golden boundaries
L=[g,2*g//2+1]; L=[g,g+1]
while L[-1]<p[NMAX]: L.append(L[-1]+L[-2])
import bisect
def block(v): return bisect.bisect_right(L,v)-1
groups={}
for n in range(8209,NMAX+1):
    v=p[n]+2; k=block(v)
    if k<1: continue
    j=k.bit_length()-1
    fz=(v%5==0 or v%7==0) and all(v%c for c in core)
    lt=(n%35==19)
    if fz: groups.setdefault(('frozen',j),[]).append((k,v))
    if lt: groups.setdefault(('late',j),[]).append((k,v))
last=block(p[NMAX]+2)
print('last block',last,flush=True)
for key in sorted(groups):
    typ,j=key
    if 2**(j+1)-1>last: continue  # incomplete group
    L2=groups[key]; m=len(L2); best=1; cnt={2:0,3:0,5:0}
    vs=[v for _,v in L2]
    if m>12000: print(typ,j,'skip, coins',m); continue
    for a in range(m):
        va=vs[a]
        for b in range(a+1,m):
            q=gcd(va,vs[b])
            if q>best: best=q
            if q>1:
                for C in cnt:
                    if q>2**(C*(j+1)): cnt[C]+=1
    print(f'{typ} group {j}: coins {m}, pairs {m*(m-1)//2}, log2 max gcd {math.log2(best):.1f}, b(C=2,3,5)={2*(j+1)},{3*(j+1)},{5*(j+1)}, bad pairs C2 {cnt[2]} C3 {cnt[3]} C5 {cnt[5]}',flush=True)
print('time',round(time.time()-t))
