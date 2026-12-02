from math import sqrt,floor,ceil
def Rmin(H,y,b):
    # smallest R with H + b R(R+1)/2 <= y (R+1); f(R)=b/2 R^2 + (b/2 - y) R + H - y <= 0
    A=b/2;B=b/2-y;C=H-y
    D=B*B-4*A*C
    if D<0: return None
    r1=(-B-sqrt(D))/(2*A); return max(0,ceil(r1))
def worst(g0,gmax,tauf,yf=0.694,Hf=1.39,add=320):
    w=0
    for g in range(g0,gmax):
        tau=lambda j:tauf*2.0**j
        S=sum(1/tau(j) for j in range(g,g+80))
        H=Hf*2.0**g+add
        for j in range(g0,g):
            y=yf*2.0**j+add;b=5*(j+1)
            c=2.0**j/tau(g); R=Rmin(H,y,b)
            if R is not None: c=min(c,R/tau(j))
            S+=c
        w=max(w,S)
    return w
for name,tf in (('model 0.05 (all coprime, not provable)',0.0518),('35m+19 best possible ~1/500',1/500),('proved supply 1/1225',1/1300)):
    for g0 in range(8,120):
        if worst(g0,g0+60,tf)<=0.25: print(f'{name}: start group {g0}, h about {0.481*2**g0:.1e}'); break
    else: print(name,'none below 2^120')
