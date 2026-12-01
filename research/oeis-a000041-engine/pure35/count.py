from math import gcd,log2
N=8300
p=[1]+[0]*N; pent=[];j=1
while j*(3*j-1)//2<=N:
    e=1 if j%2 else -1; pent+=[(j*(3*j-1)//2,e),(j*(3*j+1)//2,e)]; j+=1
for n in range(1,N+1):
    s=0
    for g,e in pent:
        if g>n: break
        s+=e*p[n-g]
    p[n]=s
T=[];K=[]
for k in range(12,8209):
    w=p[k]+2
    if gcd(w,35)>1 and not any(w%u==0 for u in T): T.append(w);K.append(k)
print('small',T[:24])
for b in (60,65,70,75,80,82,84,86,88,90,95,100,110):
    n=sum(t<2**b for t in T)
    A=T[:n]
    for x0 in (26,27,28):
        # ladder: greedy from a window of 2^x0+1
        W=2**x0; lad=[]
        rest=A[22:]
        while True:
            c=[t for t in rest if t<=W+1 and t not in lad]
            if not c: break
            lad.append(c[-1]); W+=c[-1]
            if W>=2**b: break
        base=[t for t in A if t not in lad]
        print('b',b,'n',n,'x0',x0,'ladder',len(lad),'reach %.1f'%log2(W),'base',len(base),'log2 base sum %.1f'%log2(sum(base)),'spare bits %.1f'%(len(base)-log2(sum(base))),'right',len(base)-22)
