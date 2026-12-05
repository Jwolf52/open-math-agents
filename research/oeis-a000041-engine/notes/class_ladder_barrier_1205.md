# A000041 C3 (R1.H2): class-certified ladders cannot reach all scales

Date: 2026-12-05. Status: heuristic barrier (random model). Not a theorem about p(n).
Script: skew_budget.py (copy in this folder).

## Scope

This note is about the infinite tail of R1.H2 (every n > 2e11). It does not repeat the
finite certificates (asieke, medvedev1088, Takagi-Masao to 2^4097).

## Definitions

- Weight: w = p(k) + 2. Scale X = p(k). Write s = sqrt(k), e = log2 X, about 3.7 s.
- Ladder: a family that grows a covered interval by overlap. It needs one weight in
  each dyadic band [Y, 2Y) of the range. Our Chain/Levels engines, the finite
  certificates, and the lower 5-divisible family of Takagi note #1203964 are ladders.
- Class of a weight: a pair (D, N) of disjoint sets of primes >= 5.
  D = primes known to divide w. N = primes known not to divide w, from a
  Ramanujan or Ahlgren-Ono progression (p(k) = 0 mod prod N, so w = 2 mod prod N).
  By Radu (Ahlgren-Ono conjecture), each prime in N divides the progression modulus.
- Class certificate for a pair w < w': ratio < 2, or both w, w' = 2 mod m with
  ratio < m + 1, or a prime in D(w) and N(w'). No other fact about the pair.

## Claim (random model)

If each prime l >= 5 divides w with chance 1/l and each N-prime costs density 1/l,
then for large e no class-certified ladder exists over a range of 2^e.

## Argument

1. Take picks from the ladder with each ratio > 2(M + 1), where M is the largest
   N-product in use. Ratio and congruence cannot protect two picks. So for picks
   i < j, D(i) and N(j) must meet. Also D(i) and N(i) are disjoint.
2. This is the skew Bollobas condition (Lovasz 1977, Frankl 1982). So the number of
   picks is at most C(a + b, a), with a = max |D| and b = max |N|.
3. A pattern of total size n has density at most 5^-n. Among all about 0.54 s e
   candidate weights, a pattern exists only if 5^n <= 0.54 s e. So the number of
   picks is at most about (2 s^2)^0.43, which is about s^0.86.
4. The ladder needs about e / log2(2M + 2) picks, which is about 3.7 s / (2 log2 s).
5. s / log s grows faster than s^0.86. The table in skew_budget.py shows that the
   need is more than the allowance at every s tested (30 to 10^6).

## What this does NOT show

- It does not show that a ladder fails to exist. A ladder can exist and be true.
  It shows that congruence classes and fixed-prime divisibility cannot prove it.
- Pair-specific facts are not in the model: Takagi's fixed-quotient bound, Fan
  sparse deletions (quotient <= j^eta), our product-operator bound (large q cannot
  divide a full window), and finite computation.
- Non-ladder constructions are not in the model: Takagi's difference blocks and
  per-target circle-method counts.

## Dead end from this session (correction)

First, I tried an entropy version of this barrier (total exponent < 1). It is wrong.
Takagi's fixed-quotient pruning lets one band have any fixed ratio R. Then the entropy
budget is 0.21 ln R per unit density, which exceeds 1 for R >= 29. Only the ladder
version above stays.

## Consequence for the plan

Any proof of the R1.H2 tail must use at least one of these:
- (P) pair-specific bounds on p(k) + 2 mod w for w that grows with the scale
  (FarSmall: few multiples of a far smaller weight in a band of length sqrt k), or
- (Q) a non-ladder construction at every level, for example difference blocks
  for the lower family as well as for the upper band.
A class-certified lower ladder (5-divisible weights, then 35-divisible weights,
and so on) is a dead end. Do not spend effort on it.
