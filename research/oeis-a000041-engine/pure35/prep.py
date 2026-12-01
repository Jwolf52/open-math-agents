exec(open('plan2.py').read().split("for b in (65")[0])
n,st,base=mk(80,22,2**28)
tgt=sum(base)//2
import json
# continue the ladder to the top weight
W=2**28+sum(s[0] if len(s)==1 else s[1]-s[0] for s in st); top=p[8209]+2
used=set(x for s in st for x in s)|set(base); steps=list(st)
free=[t for t in T if t not in used]
while W<top:
    c=[t for t in free if t<=W+1]
    if not c or c[-1]*8<W:
        best=None
        for i in range(len(free)):
            if free[i]>W*2**6: break
            for j in range(i+1,len(free)):
                d=free[j]-free[i]
                if d>W+1: break
                if best is None or d>best[0]: best=(d,free[i],free[j])
        assert best; steps.append(best[1:]); free.remove(best[1]); free.remove(best[2]); W+=best[0]
    else:
        steps.append((c[-1],)); W+=c[-1]; free.remove(c[-1])
lo=tgt+sum(s[0] for s in steps if len(s)==2)
print('steps',len(steps),'pairs',sum(len(s)==2 for s in steps),'lo bits',lo.bit_length(),'weights',len(base)+sum(map(len,steps)),'W>=top',W>=top)
idx={p[k]+2:k for k in range(12,8300)}
json.dump(dict(base=[idx[t] for t in base],steps=[[idx[x] for x in s] for s in steps],tgt=str(tgt),lo=str(lo)),open('core.json','w'))
open('base.txt','w').write('%d %d\n'%(len(base),tgt)+'\n'.join(map(str,base)))
