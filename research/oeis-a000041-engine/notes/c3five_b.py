import sys, math
K = int(sys.argv[1]); MAXBITS = int(float(sys.argv[2]))
p = [1] + [0]*K
for n in range(1, K+1):
    s, j = 0, 1
    while True:
        g1 = j*(3*j-1)//2
        if g1 > n: break
        sg = 1 if j % 2 else -1
        s += sg*p[n-g1]
        g2 = j*(3*j+1)//2
        if g2 <= n: s += sg*p[n-g2]
        j += 1
    p[n] = s
ks = [k for k in range(4, K+1) if (p[k]+2) % 5 == 0]
sel = []
for k in ks:
    w = p[k]+2
    if all(w % (p[j]+2) for j in sel): sel.append(k)
u = [(p[k]+2)//5 for k in sel]
print(f"{len(sel)} weights in antichain (of {len(ks)})")
bits, tot = 1, 0
for i, v in enumerate(u):
    tot += v
    if tot > MAXBITS: print("bit budget reached at weight", i); break
    bits |= bits << v
    # longest run of 1s: use string scan on the middle part only every few steps
    if i % 4 == 3 or i == len(u)-1:
        s = bin(bits)[2:]
        runs = max((len(r) for r in s.split('0')), default=0)
        nxt = u[i+1] if i+1 < len(u) else None
        if nxt and runs >= nxt:
            # find run location
            s = s[::-1]; best=(0,0); st=None
            for x,ch in enumerate(s):
                if ch=='1':
                    if st is None: st=x
                    if x-st>best[1]-best[0]: best=(st,x)
                else: st=None
            lo, hi = best
            print(f"after {i+1} weights (k<= {sel[i]}): run [{lo},{hi}] length {hi-lo+1} >= next u {nxt}")
            ext_hi = hi
            for v2 in u[i+1:]:
                if v2 <= ext_hi-lo+1: ext_hi += v2
                else: print("extension stops at", v2); break
            print(f"C3[5] covers 5j for j in [{lo}, {ext_hi}] ({len(str(5*ext_hi))} digits), using k <= {K}")
            break
        if i % 20 == 19: print(f"  {i+1} weights, sum {tot}, longest run {runs}")
