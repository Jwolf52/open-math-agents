import json
from math import gcd
N=8210
p=[1]+[0]*N; pent=[];j=1
while j*(3*j-1)//2<=N:
    e=1 if j%2 else -1; pent+=[(j*(3*j-1)//2,e),(j*(3*j+1)//2,e)]; j+=1
for n in range(1,N+1):
    s=0
    for g,e in pent:
        if g>n: break
        s+=e*p[n-g]
    p[n]=s
c=json.load(open('core.json')); base=[p[k]+2 for k in c['base']]; steps=[[p[k]+2 for k in s] for s in c['steps']]
allw=base+[x for s in steps for x in s]; top=p[8209]+2
print('weights',len(allw),'distinct',len(set(allw))==len(allw),'gcd35',all(gcd(t,35)>1 for t in allw),'below top',max(allw)<top)
print('antichain',all(i==j or allw[i]%allw[j] for i in range(len(allw)) for j in range(len(allw))))
left=base[:22]; right=base[22:]; assert left==sorted(left)
b=1
for w in left: b|=b<<w
tgt=int(c['tgt']); LEN=2**28+1; full=(1<<LEN)-1; O=0; cnt=0
rows=[tuple(map(int,l.split())) for l in open('cert.txt')]
O=bytearray(0)
acc=0
for m0,m1,_ in rows:
    m=m0|(m1<<64); s=sum(r for i,r in enumerate(right) if m>>i&1)
    d=s-tgt
    x=(b<<d) if d>=0 else (b>>-d)
    acc|=x&full
print('window full',acc==full,'rows',len(rows))
lo=tgt;W=2**28
for s in steps:
    if len(s)==1: assert s[0]<=W+1; W+=s[0]
    else:
        a,q=s; assert a<q and q-a<=W+1; lo+=a; W+=q-a
print('ladder ok, lo',lo==int(c['lo']),'lo<=2^128',lo<=2**128,'width>=top',W>=top)
print('lo',lo)
