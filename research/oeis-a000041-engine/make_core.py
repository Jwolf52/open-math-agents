from math import gcd,isqrt
N=125000
p=[1]+[0]*N; pent=[];j=1
while j*(3*j-1)//2<=N:
    e=1 if j%2 else -1; pent+=[(j*(3*j-1)//2,e),(j*(3*j+1)//2,e)]; j+=1
for n in range(1,N+1):
    s=0
    for g,e in pent:
        if g>n: break
        if e>0: s+=p[n-g]
        else: s-=p[n-g]
    p[n]=s
K=[];T=[]
for k in range(12,160):
    w=p[k]+2
    if (gcd(w,35)>1 or k>=61) and not any(w%u==0 for u in T):
        K.append(k);T.append(w)
        if len(K)==29: break
tot=sum(T);lo=27429501;W=tot-2*lo
print('base',K,'tot',tot,'W',W)
target=p[8209]+2
while W<target:
    # the largest usable index, prefer weights sharing a factor with 35
    import bisect
    k=bisect.bisect_right(p,W+1-2,12,8209)-1
    k=min(k,8208)
    best=None
    for c in range(k,max(K[-1],k-80),-1):
        w=p[c]+2
        if any(w%u==0 for u in T) : continue
        if gcd(w,35)>1: best=c;break
        if best is None: best=c
    if best is None: print('stuck',k,W.bit_length());break
    K.append(best);T.append(p[best]+2);W+=p[best]+2
print('total',len(K),'W>=target',W>=target,'non35 in ladder',sum(gcd(t,35)==1 for t in T[29:]),'last',K[-5:])
assert all(T[i]%T[j] for i in range(len(T)) for j in range(len(T)) if i!=j)
print('budget',lo, 'min W-tot',W+2*lo==sum(T))
non=[t for t in T if gcd(t,35)==1]; print('non35',len(non),'sum 1/z %.2e'%sum(1/t for t in non))
hits=[(m,[z for z in non if (p[35*m+19]+2)%z==0]) for m in range(234,(N-19)//35+1)]
print('uppers',len(hits),'hits',[h for h in hits if h[1]])
U=[p[35*m+19]+2 for m in range(234,(N-19)//35+1)]
print('dividing pairs among uppers',sum(1 for i in range(len(U)) for k in range(i+1,len(U)) if U[k]%U[i]==0),len(U))
open('indices.txt','w').write(','.join(map(str,K)));open('vals.txt','w').write(','.join(map(str,T)));open('top.txt','w').write(str(p[8209]+2))
