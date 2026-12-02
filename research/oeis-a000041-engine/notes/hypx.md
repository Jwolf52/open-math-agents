# HypX: the existence hypothesis (2026-12-01)

Lean: HypX.lean, `A000041.HypX.H2_of_hypX` (standard axioms). Join: JoinHypX.lean.

## Exact statement
Golden blocks start at w0 = p(8208)+2 (Lg 0 = w0, Lg 1 = w0+1, Lg(k+2) = Lg(k+1)+Lg k).
band k = weights p(n)+2 in [Lg k, Lg(k+1)) that no core coin divides.
Fix M with 100 <= M and 5M < 2^62 (for example M = 2^59).

HypX(M, K0, B): for every block k with 2^60 <= k < 2^M:
- if k < 2^63: #{v in band k : 5 | v} >= K0 + B(k) + 2^(log2 k - 11)
- if k >= 2^63: #{v in band k : 7 | v and 5 does not divide v} >= K0 + B(k) + 2^(log2 k - 11)

In simple words: every golden block in the range has enough coins p(n)+2 divisible by 5 (level 1),
or divisible by 7 and not by 5 (level 2). Equivalently p(n) = 3 mod 5, or p(n) = 5 mod 7 and p(n) != 3 mod 5.

## What H2 then needs (all other parts are proved in Lean)
1. Bridge: a good coin in each block below K0 (finite).
2. Seed and Size' for blocks K0 to 2^60 (finite).
3. CondO with b j = 5(j+1) (infinite, about gcds).
4. HypX (infinite, existence).
5. ETiny from block 2^(2^(M-4)) on (infinite, divisibility; with M = 2^59 this is a tower of height 3).
6. B(k) <= k/4096 from block 2^M on.
Proved: Numbers (g1 = 60), supply for level 3 (indices 35m+19), all ETiny below 2^(2^(M-4)).

## Data (n < 10^7, blocks up to 16356; levels57.py)
- Level 1 (5 | coin): share 0.159 of all indices; about 0.0116 k coins in block k near k = 16000; only block 0 empty.
- Level 2 (7 | coin, 5 does not): share 0.0235; about 0.0017 k near k = 16000; last empty block 3421.
- Need: K0 + B + k/2048 (about 0.0005 k). Margin about 20x (level 1) and 3x (level 2) if K0 is much smaller than k (K0 <= 2^50 is enough).
- The data stop at block 16356, far below 2^60. HypX is an extrapolation.

## Known results (step 4)
Ono (2000) and Ahlgren-Boylan: #{n <= X : p(n) = r mod l} >> sqrt(X)/log X for primes l >= 5. This is too sparse for
one value in each block (a block has about 0.37 sqrt(n) indices). No short-interval result is known.
