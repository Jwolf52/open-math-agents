# ETiny step 3: the prime-11 scheme (2026-12-01, sub agent 3)

Script: etiny_prime11.py. Data: p11/m5.bin, m7.bin, m11.bin, m13.bin (p(n) mod 5, 7, 11, 13 for n < 10^7, from p11/pmod.c and p11/pmod57.c).

## Paper check
- Index class: n = 19 mod 35 and n = 6 mod 11 gives n = 369 mod 385. Then 5, 7, 11 divide p(n), so the coin is 2 mod 5, 7, 11.
- u 234 has 320 bits (log2 = 319.49). With b j = 5(j+1), the first tiny group is j = 63 (block 2^63).
- No tiny relation exists between two blocks below 2^63. So the split point is exactly T = 2^63:
  blocks below T are "frozen" (coin divisible by 11), blocks from T on are "late" (index 369 mod 385).
  A block from T on is a dividend of a tiny relation, so it cannot be frozen. A block below T is never a dividend. No overlap.
- Range: a late coin of block 2^63 has about 0.694*2^63 + 320 = 6.4e18 bits. It is tiny from group 1.28e18.
  So the scheme removes ETiny for blocks k < 2^(1.28e18). After that a second level (second prime) is necessary.
- Changed conditions: Bridge (coins below K0 must be divisible by 11), Seed/Size/Numbers in [K0, 2^63) (only coins divisible by 11),
  supply after 2^63 (class 369 mod 385). CondO does not change (fewer coins only helps).
- Problem: block 0 is [g, g+1) = {u 234}. Its only coin is not divisible by 5, 7 or 11. It is tiny from group 63 in every design.
  Fix: change Lg 1 (for example Lg 1 = 2g) so that block 0 has about 49 indices.

## Supply cost
- Late class only after 2^63: this does not move the start (the start depends on groups near K0). Tail sums after group 63 stay tiny.
- If the class 369 mod 385 is used from K0 on: start group 34 (h about 8.3e9) instead of 27 (startmodel.py, tauf 1/(1300*11)).
- In [K0, 2^63) the LLL must use coins divisible by 11. Their number is NOT proved. Data: about k/230 (any index, coprime to 35).

## Data (n < 10^7, blocks 0..16356)
- Class 19 mod 35, coin divisible by 11: ratio 0.907 x 1/11 (expected 10/11 x 1/11, because 1/11 of the class is 369 mod 385). 4953 blocks have none; last such block 16345. Not usable.
- Any index, coin coprime to 35, divisible by 11: 22 blocks have none (0, 9, 19, 48, ..., last 1113). Mean 69 per block near k = 16000.
- Any index, coin divisible by 5 or 7: only block 0 has none. Min 17 for blocks 1000..16356. Mean 298 near k = 16000.
- Late class 369 mod 385: all coins are 2 mod 11 (checked). Min 1 per block from block 6000.
- p(11m+6) = 0 mod 11 checked to 2e5. Atkin: p(17303n+237) = 0 mod 13 checked for n = 0..10 (17303 = 11^3 * 13).

## Variant without 11
Frozen coins divisible by 5 or 7 never divide late coins of class 19 mod 35 (those are 2 mod 5 and 7). No supply loss, no new congruence.
But such coins are not coprime to 35, so E40 (core coins with gcd(x,35) > 1 cannot divide upper coins) breaks.
It needs a new check: no core coin divides a frozen coin.

## Lean cost
- p(11m+6) = 0 mod 11 is not in our files, Mathlib or open-math-agents. Rama proves 5 and 7 with Jacobi's identity (656 lines).
  Mod 11 needs Winquist's identity or modular forms: estimate 2000-5000 lines.
- Atkin's mod 13 congruence needs modular forms of level 13*11^3: not practical.

## Verdict
The scheme moves ETiny from 2^63 to 2^(1.28e18) and replaces the upper bound by an existence hypothesis
("each block in [1114, 2^63) has a coin coprime to 35 and divisible by 11"). Data supports it, but it is not proved.
It does not prove ETiny. The Lean cost of the 11 congruence is high.
