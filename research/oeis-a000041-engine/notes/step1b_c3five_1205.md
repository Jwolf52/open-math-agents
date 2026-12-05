# Step 1b (2026-12-05): R1.H2 = finite + B1 (at 2^e) + C3[5]

Lean: engine/Bands.lean, theorem H2_of_C3five. Axioms: propext, Classical.choice, Quot.sound.

## Correction of Step 1
H2_of_parts needed B1 at EVERY X and one common lower family. Both are not necessary.
- B1 is needed only at X = 2^e (as Takagi-Masao states it). Use e = log2(n - 5 L0).
- The lower part needs one antichain FOR EACH TARGET, not a common family.
So B3 becomes C3[5]: for every j >= L0, 5j is a sum of weights p(k)+2 that are multiples
of 5, with no one dividing another. Size condition: 5 (L0 + m_e) <= A_e (true for large e).

## Consequence (important for the plan)
C3[5] is a statement of the SAME TYPE as C3, on a sparser subsequence. The B1 + B3 route
does not make the problem smaller. It moves it one level down. Repeating the method needs:
(a) a power-saving B1 (error X^(1-kappa), not X exp(-(log log X)^2/200)), so that the number
    of levels is about log log X; and
(b) supply: weights with p(k) = -2 mod l in short index windows, for l = 5, 7, 11, ...
Both are open. (b) is a standard open question (p(n) mod l in short intervals).

## Numbers (c3five.py, c3five_b.py, k <= 2500)
- w = p(3)+2 = 5 divides every 5-divisible weight. C3[5] must exclude it.
- Next 5-divisible weights: k = 25 (1960), 28 (3720), 33, 35, 40, 41, ...
- Fraction of 5-divisible weights: 0.156 = (4/5)(1/5) - matches equidistribution off the
  Ramanujan class k = 4 mod 5.
- Largest index gap / sqrt(k) (k > 100): 2.09. One doubling is 0.54 sqrt(k). So supply has
  gaps of about 4 doublings (ratio about 15).
- Without w = 5, all 390 such weights up to k = 2500 form an antichain (no division found).
- Density about 0.084 sqrt(k) per doubling. A covered run can start only near k = 600
  (values about 10^25). Exact bitsets cannot reach this; a finite C3[5] certificate needs
  a reserve/difference-block construction.
