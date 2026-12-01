exec(open('count.py').read().split("print('small'")[0])
from math import log2
def mk(b,nl,W0):
    n=sum(t<2**b for t in T); A=T[:n]; W=W0; used=set(); steps=[]
    rest=A[nl:]
    top=T[n]   # the first weight after the base range
    while W+1<top:
        free=[t for t in rest if t not in used]
        c=[t for t in free if t<=W+1]
        s=c[-1] if c else 0
        best=None
        for i in range(len(free)):
            for j in range(i+1,len(free)):
                d=free[j]-free[i]
                if d>W+1: break
                if best is None or d>best[0]: best=(d,free[i],free[j])
        # prefer a single if it grows at least half as much as the pair
        if s and (best is None or s*2>=best[0]): steps.append((s,)); used.add(s); W+=s
        elif best and best[0]>W//8: steps.append(best[1:]); used|={best[1],best[2]}; W+=best[0]
        else: return None
    base=[t for t in A if t not in used]
    return n,steps,base
for b in (65,70,75,80,85,90):
  for nl in (20,21,22):
    for x0 in (25,26,27,28,29,30):
        r=mk(b,nl,2**x0)
        if r:
            n,st,base=r
            print('b',b,'n',n,'left',nl,'x0',x0,'steps',len(st),'pairs',sum(len(s)==2 for s in st),'base',len(base),'log2S %.1f'%log2(sum(base)),'spare %.1f'%(len(base)-log2(sum(base)))); break
