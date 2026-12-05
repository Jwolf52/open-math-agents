# Steps 1-2 (2026-12-05): exact split of R1.H2 into B1 + B3, and the B3 pair split

Lean file: oma-a41/engine/Bands.lean. Compiles; axioms propext, Classical.choice, Quot.sound.

## Step 1 (done, in Lean)
- UpperBand X A m (B1), LowerFamily A m L (B3) defined exactly.
- B2 proved: a multiple of 5 cannot divide a weight = 2 mod 5; the reverse fails by size.
- rep_of_bands: B1 + B3 at one scale give every n in [X+5L, 2X+5L].
- H2_of_parts: finite part (2e11 < n < 2 X0 + 2) + B1 for ALL X >= X0 + B3 for all X >= X0
  (with 10 L <= X) give the exact R1.H2 statement. Uses X = ceil(n/2).
- Difference found: Takagi's B1 is stated for X = 2^e only. H2_of_parts needs every X >= X0.
  The paper proof very probably works for every X, but this is not checked.

## Step 2 (partly done)
- B3a in Lean: antichain_of_far (distinct weights + no far pair => antichain).
  two_mul_le_of_dvd: a proper divisor is at most half.
- farFree_of_split: far pairs split at any quotient bound Q (mid zone / big zone).
- Open small item: Set.InjOn w (distinct weights). True since p is strictly increasing
  for k >= 1, but not proved in Lean yet.
- B3b (fixed quotients rare, Takagi): a statement about pairs, so it applies to any
  subfamily, including the lower family. Paper only.
- B3c (Fan deletions, quotient <= j^eta, Takagi): DOES NOT TRANSFER. It is a completeness
  statement for the full sequence w_1, w_2, ... after sparse deletions. The lower family
  must use only multiples of 5. Completeness of that subsequence is the unknown supply
  question. So the plan claim "B3a-c proved" was WRONG for B3c.
- Consequence: B3 needs (i) supply/completeness of 5-divisible weights, and (ii) control
  of far pairs. Step 2 did not make B3 reduce to "large-quotient pairs only".
