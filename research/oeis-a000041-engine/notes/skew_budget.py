# Heuristic "class certificate" ladder budget for C3 (A000041).
# Model: weight w=p(k)+2 at index k; s = sqrt(k); scale X = exp(c s), e = log2 X.
# A ladder needs one weight per doubling. Pick weights spaced by ratio > 2(M+1),
# so pairs of picks are safe only by a prime in D(lower) & N(upper) (skew Bollobas).
# Skew Bollobas (Lovasz/Frankl): picks <= C(a+b, a) <= max_n C(n, n//2),
# where a=|D|, b=|N|, all primes >= 5 and disjoint, so heuristic density <= 5^-(a+b).
# A pattern of total size n appears among all candidates (~e bands x 0.54 s) only if 5^n <= 0.54 s e.
import math
c = math.pi*math.sqrt(2/3)
print(" s       e     picks_needed  picks_allowed  barrier")
for s in [30,50,100,200,500,1000,10**4,10**5,10**6]:
    e = c*s/math.log(2)
    cand = 0.54*s*e                 # all candidate weights up to scale X (expected count)
    n = int(math.log(cand, 5))      # largest pattern size n with 5^n <= cand
    allowed = max(math.comb(m, m//2) for m in range(n+1))
    Mmax = 5**n                     # N-product cannot exceed 5^n either
    need = int(e / math.log2(2*(Mmax+1)))
    print(f"{s:>7} {e:>9.0f} {need:>12} {allowed:>14}  {'YES' if need>allowed else 'no'}")
