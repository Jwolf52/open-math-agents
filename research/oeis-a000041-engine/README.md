# OEIS A000041, clause 3 (H2): Lean engine

H2 is **not proved** here. These files reduce it to one open statement.

| File | Content | Status |
|---|---|---|
| `Engine.lean` | subset sums, weighted local lemma, `H2_of_missing : R4.H1 -> Missing -> R1.H2` | Lean accepts it, standard axioms |
| `Join.lean` | with the core proof: `Missing -> R1.H2` | Lean accepts it, standard axioms |
| `oeis-a000041.R1.H2.R4.H2.R1.lean` | official reduction form: supply, far divisors, near divisors | passes tools/check.sh; not filed, needs PR #114946 on main first |
| `WindowDvd.lean` | `L!` times a divided difference of multiples of d is a multiple of d | Lean accepts it |

## The open statement
Band k: weights p(m)+2, at least 2^144, coprime to 3380195, from 2^144 (3/2)^k to 4/3 of that.
(a) Each band has a weight. (b) Divisors in far lower bands block at most half of each band.
(c) The total density of dividing pairs with near bands is at most 1/16.
Part (b) is the main gap. Each part is needed for every k.

## How to check
Use the pinned formal-conjectures checkout and `reductions/oeis-a000041.R1.H2.R4.lean` from PR #114946.
For `Join.lean`, compile `proofs/oeis-a000041.R1.H2.R4.H1.lean` from the fork of Koutawars
(branch `oma/oeis-a000041.R1.H2.R4.H1`) as `CoreMod`, and `Engine.lean` as `EngineMod`.

## Credit
R4 and its core: Koutawars. First use of the local lemma here and the paper near-range estimate:
conwaypc98-netizen (board notes of 2026-12-01). Counting method: Rosenfeld.
