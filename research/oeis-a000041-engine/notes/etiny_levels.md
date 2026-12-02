# ETiny steps 1-5 (2026-12-01)

## Step 1: block 0
- The fix "Lg 1 = 2g" (sub agent 3) is WRONG. Chain needs v 0 <= u 234 + (empty sum), so block 0 must be one coin.
- Correct fix: a new first coin w0 = p(8208)+2 (320 bits). 7 divides w0, w0 is above every core coin (core indices <= 8176),
  and no core coin divides w0. Lean: CertW0.lean (packed certificate of p(8208), 10 s, 9.3 GB).

## Step 2: 5-or-7 design in Lean
- E47: H2 from a chain whose coins are NOT divided by any core coin (in place of "coprime to 35"), first coin w0.
- E48: golden blocks from w0 (copy of E45). E49: allowed sets (copy of E46).
- Frozen.lean, JoinFrozen.lean: H2_of_frozen. Frozen coins (blocks < T) divisible by 5 or 7; late coins (blocks >= T) divisible by neither.
  Then ETiny holds for all k < T' automatically. Only ETiny for k >= T' remains (T = 2^63, T' about 2^(1.28e18) with b = 5(j+1)).
  Other new hypotheses: hlow (2^b < w0 below T) and hmid (2^b < Lb T below T'); both are size facts.
- Standard axioms only.
- NOT proved: Size' for the frozen sets (enough coins divisible by 5 or 7 in each block below 2^63). This is the existence hypothesis.

## Step 3: CondO constant (condo3/condo_c3.py, groups 0-8)
- Sub agent 1 said "a group has about 2^(2j) pairs, so C = 3 is reasonable". WRONG: a group has 2^j blocks with about c*2^j coins each,
  so about 4^j coins and 16^j pairs. Expected bad pairs about 2^(4j)/2^(C j): C = 3 fails for large j, C = 4 is at the edge, C = 5 is safe.
- Data: largest gcd per group (frozen coins) log2 = 7.5, 8.3, 11.1, 11.7, 14.5, 19.3, 18.8, 22.6, 27.2 (j = 0..8); about log2(pairs).
  Bad pairs at C = 3 already in group 8 (one pair). No bad pairs at C = 5 from group 1 on.
- Keep C = 5 (threshold 2^63).

## Step 4: literature
- Ono (Annals 2000), Ahlgren-Boylan: for primes m >= 5, #{n <= X : p(n) = r mod m} >> sqrt(X)/log X for r != 0.
- A golden block holds about 0.37 sqrt(n) indices, so there are about sqrt(X) blocks up to X. The known count is smaller by a factor log X,
  and its n lie in sparse quadratic families (from Hecke operators with primes Q), with gaps much larger than one block.
- No short-interval result found. Existence in every block is beyond known results (Newman's conjecture in short intervals).

## Step 5: after T'
- Three levels with 5 and 7 only: L1 coin divisible by 5; L2 index 5m+4 (coin = 2 mod 5) and 7 | coin; L3 index 35m+19.
  L1 never divides L2 or L3; L2 never divides L3. This moves the end to a tower of height 3 (about 2^(2^(1.28e18)/7)).
- Data (levels57.py, n < 10^7): L1 share 0.159, only block 0 empty, min 16 from block 2000. L2 share 0.0235, last empty block 3421.
  L3 share 0.0286, no empty block.
- More levels need more primes with congruences p(An+B) = 0 mod l (Ono, Ahlgren: they exist for every prime >= 5), not practical in Lean.
- With levels for all primes, ETiny vanishes completely and the remaining input is only existence (lower-bound) hypotheses per level.
