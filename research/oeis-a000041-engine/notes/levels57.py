"""ETiny step 3 test: coins p(n)+2, n = 19 mod 35, divisible by 11, per golden block.
Needs p11/m11.bin (p(n) mod 11 for n < N), made by p11/pmod.c."""
import numpy as np, math, sys
R='/home/jf52/math-sandbox/home/oma-a41/research/p11/'
m11=np.frombuffer(open(R+'m11.bin','rb').read(),dtype=np.uint8); N=len(m11)
# exact p(n) to 8300 for log g and for a check of the asymptotic formula
P=[1]+[0]*8300
for n in range(1,8301):
    s=0;k=1
    while True:
        g1=k*(3*k-1)//2
        if g1>n: break
        sg=1 if k%2 else -1
        s+=sg*P[n-g1]; g2=k*(3*k+1)//2
        if g2<=n: s+=sg*P[n-g2]
        k+=1
    P[n]=s
def biglog(x): return math.log(x>>(x.bit_length()-60))+(x.bit_length()-60)*math.log(2)
C=math.pi*math.sqrt(2/3)
def logp(n):
    l=np.sqrt(n-1/24.0)
    return C*l-np.log(2*math.sqrt(2)*math.pi*l)+np.log(C/l-1/l**2)-math.log(2)
assert abs(logp(np.array([8300.0]))[0]-biglog(P[8300]))<1e-9, (logp(np.array([8300.0])),biglog(P[8300]))
lg=biglog(P[8209]+2); phi=(1+5**.5)/2
n=np.arange(8209,N); n=n[n%35==19]
lv=logp(n.astype(float))  # log of coin, +2 is negligible
# block: largest k with F_{k+1} g + F_k <= v  ->  log F_{k+1} <= lv - lg (to 1e-90)
F=[0,1]
while len(F)<60: F.append(F[-1]+F[-2])
x=lv-lg
k=np.floor((x+0.5*math.log(5))/math.log(phi)).astype(np.int64)-1  # Binet, valid for k+1>=?
# fix small k exactly
small=x<math.log(F[50])
for i in np.nonzero(small)[0]:
    kk=0
    while math.log(F[kk+2])<=x[i]: kk+=1
    k[i]=kk
K=k.max()
tot=np.bincount(k,minlength=K+1)
d11=np.bincount(k[m11[n]==9],minlength=K+1)
late=np.bincount(k[n%385==369],minlength=K+1)
full=K-1   # last block may be cut
print('N',N,'blocks 0 ..',full-1,'last full index', n[k<full].max())
print('check: late class coins are 2 mod 11:', bool(np.all(m11[n[n%385==369]]==0)))
for lo,hi in ((0,100),(100,1000),(1000,3000),(3000,6000),(6000,10000),(10000,full)):
    if lo>=full: break
    hi=min(hi,full); t=tot[lo:hi]; d=d11[lo:hi]; L=late[lo:hi]
    z=np.nonzero(d==0)[0]
    print(f'blocks {lo}-{hi-1}: coins/block {t.min()}-{t.max()}, 11|coin min {d.min()} mean {d.mean():.2f}, ratio {d.sum()/t.sum()*11:.3f} x 1/11, zero blocks {len(z)} (last {lo+z[-1] if len(z) else "-"}), late-class min {L.min()} mean {L.mean():.2f}')
z=np.nonzero(d11[:full]==0)[0]; print('last block with no coin divisible by 11:', z[-1] if len(z) else None, ' total zero blocks', len(z))
print('first 20 zero blocks', z[:20].tolist())
# residue distribution of p(n)+2 mod 11 on the class
print('residues of coin mod 11 (n=19 mod 35):', np.bincount((m11[n].astype(int)+2)%11,minlength=11).tolist())

# Variant: frozen coins from ANY index, coin divisible by 5 or 7 (or 11). Late coins (n = 19 mod 35) are 2 mod 5 and 7,
# so such a frozen coin never divides a late coin. This breaks the rule "coin coprime to 35" for frozen blocks.
m5=np.frombuffer(open(R+'m5.bin','rb').read(),dtype=np.uint8); m7=np.frombuffer(open(R+'m7.bin','rb').read(),dtype=np.uint8)
na=np.arange(8209,N); la=logp(na.astype(float))-lg
ka=np.floor((la+0.5*math.log(5))/math.log(phi)).astype(np.int64)-1
for i in np.nonzero(la<math.log(F[50]))[0]:
    kk=0
    while math.log(F[kk+2])<=la[i]: kk+=1
    ka[i]=kk
c57=(m5[na]==3)|(m7[na]==5)          # p = -2 mod 5 or mod 7
c5711=c57|(m11[na]==9)
for nm,c in (('5 or 7',c57),('5, 7 or 11',c5711),('11 only (any index)',m11[na]==9)):
    cnt=np.bincount(ka[c],minlength=K+1)[:full]; tt=np.bincount(ka,minlength=K+1)[:full]
    z=np.nonzero(cnt==0)[0]
    print(f'frozen {nm}: min per block {cnt.min()} (blocks 0-99 min {cnt[:100].min()}), fraction {cnt.sum()/tt.sum():.3f}, zero blocks {len(z)}, first zeros {z[:10].tolist()}')

# Level-1 with 11 that keeps "coin coprime to 35": any index, coin coprime to 35 and 11 | coin.
cop=(m5[na]!=3)&(m7[na]!=5)
c=cop&(m11[na]==9)
cnt=np.bincount(ka[c],minlength=K+1)[:full]; z=np.nonzero(cnt==0)[0]
print(f'frozen 11, any index, coprime to 35: zero blocks {len(z)}, last zero {z[-1] if len(z) else None}, first {z[:12].tolist()}, mean count at blocks 15000-16356: {cnt[15000:].mean():.1f}')
cnt2=np.bincount(ka[c57],minlength=K+1)[:full]; print('frozen 5 or 7: mean count at blocks 15000-16356:', round(cnt2[15000:].mean(),1), ' min over blocks 1000-16356:', cnt2[1000:].min())

# Three-level design with 5 and 7 only (step 5 test):
# L1 (below 2^63): coin divisible by 5.  L2: index 5m+4 (coin = 2 mod 5) and coin divisible by 7.
# L3: index 35m+19 (coin = 2 mod 5 and 7).  L1 never divides L2/L3, L2 never divides L3.
for nm,c in (('L1: 5 | coin',m5[na]==3),('L2: n=4 mod 5 and 7 | coin',(na%5==4)&(m7[na]==5)),('L3: n=19 mod 35',na%35==19)):
    cnt=np.bincount(ka[c],minlength=K+1)[:full]; tt=np.bincount(ka,minlength=K+1)[:full]
    z=np.nonzero(cnt==0)[0]
    print(f'{nm}: share {cnt.sum()/tt.sum():.4f}, zero blocks {len(z)}, last zero {z[-1] if len(z) else None}, min blocks 2000+ {cnt[2000:].min()}, mean 15000+ {cnt[15000:].mean():.1f}')
