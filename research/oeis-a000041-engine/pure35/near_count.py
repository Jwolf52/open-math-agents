from math import pi,sqrt,log,isqrt
c=pi*sqrt(2/3)
def lp(n): # log of the main term of p(n)
    v=sqrt(n-1/24); return c*v+log(1-1/(c*v))-log(4*sqrt(3)*(n-1/24))
def lu(m): return lp(35*m+19)
def reach(m): return isqrt(35*m+19)//70
# blocks sampled at several sizes
for s0 in (2500,10000,40000,250000,10**6,10**8,10**10):
    t=isqrt(s0)//50+1
    h=lu(s0)
    # near distance in blocks
    end=s0+5*reach(s0)+1; s=s0;nb=-1
    while True:
        s2=s+isqrt(s)//50+1
        if s2>end: break
        s=s2; nb+=1
    # for each f: number of (mu) with r_mu crossing f on this block
    tot=0;mx=0;nf=0; res={}
    for f in list(range(36,36+35*200,35)):
        L=log(f)
        # solve mu at both ends of the block by bisection
        def mu(m):
            lo,hi=0.0,10.0*L*sqrt(m)+50
            for _ in range(80):
                mid=(lo+hi)/2
                if lu(m+mid)-lu(m)<L: lo=mid
                else: hi=mid
            return lo
        a,b=mu(s0),mu(s0+t)   # real crossing offset increases with m
        n=int(b)-int(a)       # integers mu with a crossing inside the block
        tot+=n; mx=max(mx,n); nf+=1
    F=0.5*t*t
    print('m=%.0e h=%.0f block size %d near blocks %d | per quotient: mean %.4f max %d | t^2/2=%.0f'%(s0,h,t,nb,tot/nf,mx,F))
