# Handoff: oeis-a000041 clause 3 (H2), 2026-12-01

State: H2 is OPEN. Lean (standard axioms) proves H2 from five conditions: `A000041.HypX.H2_of_hypX` (pure35/HypX.lean, JoinHypX.lean).

## Open conditions, best first
1. Sharper size bounds in NumbersF (now g1 = 60; the model allows about 27). This shortens the finite Seed range. Elementary.
2. CondO with b j = 5(j+1): gcd of two coins in one size group <= 2^b. Data to group 8 agree (notes/condo_c3.py). Do NOT use C = 3 (a group has about 16^j pairs).
3. HypX (notes/hypx.md): enough coins with 5 | p(n)+2 (blocks 2^60..2^63), and 7 | p(n)+2, 5 does not (2^63..2^M). Needs a short-interval result for p(n) mod 5 and 7 (none known; Ono gives only sqrt(X)/log X globally).
4. ETiny after block 2^(2^(M-4)). A next level needs a congruence mod another prime (11: Winquist, 2-5k Lean lines).
5. Bridge and Seed below 2^60: finite but far too large for a computer.

## Build
Pinned formal-conjectures checkout, Lean v4.33.1. Each file imports the previous ones (E44 -> E45 -> E46/E47 -> E48 -> E49 -> Frozen -> SupplyF/NumbersF -> Levels -> HypX).
Kernel tips: keep p(8209)+2 and similar values behind names (u, W0v); never write 2^(2^59) literally (the kernel refuses it), use a variable M.

## Dead ends (notes/deadend_spread.md, etiny_levels.md)
Levels with many tag primes, gadgets from large coins only, circle method with large coins only, full Lean check of Bridge, "Lg 1 = 2g", start 3e4 (needs unproved mod 5, 7 equidistribution).

Board note text is in notes/board_note.md (not posted: desk queue full on 2026-12-01). Anyone with a lease may post it.
