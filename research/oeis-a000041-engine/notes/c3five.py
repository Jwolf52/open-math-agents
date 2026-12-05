# Test C3[5]: multiples of 5 as sums of 5-divisible weights w=p(k)+2 (k>0), no divisibility.
import sys, math
K = int(sys.argv[1]) if len(sys.argv) > 1 else 2500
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
assert p[100] == 190569292
ks = [k for k in range(4, K+1) if (p[k]+2) % 5 == 0]
# supply: largest index gap relative to sqrt(k)
gaps = [(b-a)/math.sqrt(b) for a, b in zip(ks, ks[1:]) if b > 100]
print(f"K={K}: {len(ks)} five-divisible weights (fraction {len(ks)/K:.3f}); max gap/sqrt(k) beyond 100 = {max(gaps):.3f}")
# greedy antichain in increasing order (a larger weight cannot divide a smaller one)
sel = []
for k in ks:
    w = p[k]+2
    if all(w % (p[j]+2) for j in sel): sel.append(k)
print(f"greedy antichain keeps {len(sel)} of {len(ks)}; first: {sel[:12]}")
u = [(p[k]+2)//5 for k in sel]
# exact subset sums of the small part, then extension by overlap
LIM = 3_000_000
bits = 1
i = 0
while i < len(u) and u[i] <= LIM:
    bits |= bits << u[i]; i += 1
bits &= (1 << (LIM+1)) - 1
s = bin(bits)[2:][::-1]
best = (0, -1); run = None
for x, ch in enumerate(s):
    if ch == '1':
        if run is None: run = x
        if x - run > best[1] - best[0]: best = (run, x)
    else: run = None
lo, hi = best
print(f"small part ({i} weights, u<= {LIM}): longest run of normalized sums [{lo},{hi}]")
# sums of the small part are symmetric; extend with the rest in order
total_small = sum(u[:i])
for v in u[i:]:
    if v <= hi - lo + 1: hi += v
    else:
        print(f"extension stops at u={v} (interval length {hi-lo+1})"); break
print(f"C3[5] holds for 5j with j in [{lo}, {hi}]; 5*hi has {len(str(5*hi))} digits; L0={lo}")
