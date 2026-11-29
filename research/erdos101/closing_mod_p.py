import random,sys
def run(name,F,p,trials,seed=1):
    random.seed(seed)
    C=[(x,y) for x in range(p) for y in range(p) if F(x,y)%p==0]
    idx={q:i for i,q in enumerate(C)};n=len(C);L={}
    def third(a,b):
        k=(a,b) if a<b else (b,a)
        if k not in L:
            (x,y),(u,v)=C[a],C[b]
            L[k]=[i for i in (idx.get(((x+t*(u-x))%p,(y+t*(v-y))%p)) for t in range(2,p)) if i is not None and i not in k]
        return L[k]
    best=[]
    for _ in range(trials):
        y,w=random.sample(range(n),2)
        base=[(P,z,z2) for z in range(n) if z!=y for P in third(y,z) if P!=w for z2 in third(P,w)]
        out=[]
        for y2 in range(n):
            if y2==y: continue
            cnt={};U=0
            for P,z,z2 in base:
                if z==y2: continue
                for q in third(y2,z):
                    U+=1
                    if z2!=q:
                        for k in third(z2,q): 
                            if k!=w: cnt[k]=cnt.get(k,0)+1
            if U: out.append((max(cnt.values(),default=0),U))
        out.sort(reverse=True); best.append((out[:3],sum(1 for a,b in out if a>=max(12,b/4)),len(out)))
    print(name,'p',p,'#C',n); [print('   top(max overlap,total):',b[0],' #y2 with overlap>=25%:',b[1],'/',b[2]) for b in best]
p=43
run('cubic y^2=x^3+x+3',lambda x,y:y*y-x**3-x-3,p,2)
run('Fermat4',lambda x,y:x**4+y**4-2,p,3)
run('x^4+y^4+3x^2y^2-5',lambda x,y:x**4+y**4+3*x*x*y*y-5,p,3)
run('Klein',lambda x,y:x**3*y+y**3+x,p,3)
run('graph x^4',lambda x,y:y-x**4,p,3)
run('graph x^5-x',lambda x,y:y-x**5+x,p,3)
run('two-conic-like x^2y^2=1+x',lambda x,y:x*x*y*y-1-x,p,3)
run('nodal rational quartic',lambda x,y:(x*x+y*y)**2-3*(x*x-y*y),p,3)
run('quintic y^5=x^5+3',lambda x,y:y**5-x**5-3,41,3)
run('sextic y^3=x^6+2 ',lambda x,y:y**3-x**6-2,p,2)
