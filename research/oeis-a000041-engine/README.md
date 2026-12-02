# OEIS A000041, clause 3 (H2): Lean engine

## Newest form: LargeSum (weakest)
`pure35/Join41.lean`: **`LargeSum -> R1.H2`** and `Chain -> Gadgets -> Sum1`, standard axioms. OPEN.
`LargeSum` (in `E41.lean`): for each t from `total 2266` on, one antichain of weights p(k)+2 that no core
weight divides, each at least g = p(8209)+2, with sum in [t - g, t]. Any method is permitted.
Its form follows R4.H2 of Koutawars (PR #114946). Compile E41 as `E41Mod`.

## Newest form: Chain (weakest)
`pure35/Join40.lean`: **`Chain -> R1.H2`** and `Far -> Unblocked -> Choice -> Chain`, standard axioms, no other
hypothesis. All four are OPEN. `Chain` (in `E40.lean`): for each t there is a finite antichain of weights
p(k)+2, coprime to 35 and at least p(8209)+2, where each is at most p(8209)+2 plus the sum of the earlier
ones, and the total plus p(8209)+2 is more than t. Any index k is permitted. Compile E40 as `E40Mod`.

## Newest form: one condition, Far
`pure35/Join39.lean`: **`Far -> R1.H2`**, standard axioms, no other hypothesis. `Far` (in `E39.lean`) is OPEN.
Upper weights are 2 mod 35, so a quotient of two of them is 1 mod 35. Ratios below 36 give no division.
Blocks are `Near` if five uses of the ratio bound (factor 32) reach across them: density zero, proved.
`Far`: from block 2266 on, lower blocks that are not near block at most half of a block. This Near is
shorter than the one in E38, so Far covers more pairs than the far part of `Tail`. `H2_of_near` keeps
near as a free choice. Compile E39 as `E39Mod` after CoreP3 and Fin2.

## Newest form: no core condition (folder pure35)
`pure35/Join38.lean`: **`Tail -> R1.H2`** with standard axioms and no other hypothesis. Here `Tail` (in
`E38.lean`) does not mention the core: each of the 412 core weights shares a factor with 35, so none
divides an upper weight. Two conditions remain, far and near, for blocks from 2266 on. OPEN.
Compile in order: Rama, PT, PT2, Core, Fin1, Fin2 (names below), CoreP1 to CoreP3 as `CoreP1Mod` to
`CoreP3Mod`, W0 to W31 before CoreP3, E38 as `E38Mod`. FinMod is the merged R1.H2.R2.H1 (solution
renamed `OMA.finSolution`). Each W file needs about 15 s and up to 18 GB of memory.
`verify.py` checks the certificate with exact integers (python3, no packages).

## Newest form: the finite part of divisibility is proved too
`Join37.lean`: **`Tail -> R1.H2`**, standard axioms, no other hypothesis. `Tail` (in `E37.lean`) is OPEN.
It has only the conditions that involve a block from number 2266 on (partition indices from 87519).
Extra files: `PT2.lean` (`PT2Mod`), `Fin1.lean` (`Fin1Mod`, values to index 87484), `Fin2.lean` (`Fin2Mod`,
2566245 pairs and all core weights, no divisor), `E37.lean` (`E37Mod`). About 5 minutes of Lean time.

## Previous form: only divisibility is left
`Join36.lean`: **`Divisibility -> R1.H2`**, axioms propext, Classical.choice, Quot.sound, no other
hypothesis. Divisibility is OPEN, so H2 is not proved.

| File (compile as) | Content |
|---|---|
| `Rama.lean` (`RamaMod`) | Ramanujan mod 5 and 7 for `a` |
| `PT.lean` (`PTMod`) | partition numbers from one packed 2-adic inverse |
| `Core.lean` (`CoreCert`) | certified p(n) up to index 8209; a finite antichain of 346 weights covers a full interval |
| `E36.lean` (`E36Mod`) | core, supply, spacing proved; `H2_of_divisibility` |
| `Join36.lean` | joins the merged ratio bound PR #45041 as `RatioMod` (rename `OMA.solution` to `OMA.ratioSolution`) |

`make_core.py` makes the lists in `Core.lean`. `E35.lean`, `Join35.lean` and `Engine.lean` are older forms.

## Newest form: supply is a theorem
| File | Content |
|---|---|
| `Rama.lean` | p(5m+4) = 0 mod 5 and p(7m+5) = 0 mod 7 for `a`; weights at 35m+19 are coprime to 35 |
| `E35.lean` | `H2_of_divisibility`; blocks of indices 35m+19 from index 8209; supply and ratios are proved |
| `Join35.lean` | `Core35 -> Divisibility -> R1.H2`, standard axioms, nothing else assumed |

Compile `Rama.lean` as `RamaMod`, `E35.lean` as `E35Mod`, and the merged proofs of R1.H2.R1.H2 and
R1.H2.R2.H1 as `RatioMod` and `FinMod` (rename `OMA.solution` as stated in `Join35.lean`).
Open: `Core35` (finite) and `Divisibility` (research). Credit: ratio bound PR #45041, finite range
PR #68699, pentagonal product identity EmadY (PR #19989).

# First form (core for six primes)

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

## Update 2026-12-01: golden blocks, levels, HypX (pure35/E42-E49, Supply*, NumbersF, Levels, HypX)
- E42-E45: few-divisor bound, golden-ratio blocks (Lg(k+2) = Lg(k+1) + Lg k), Seed in place of E-start.
- E46/E49: allowed sets per block. ETinyLow: ETiny is empty below block 2^63.
- CertW0, E47, E48: new first coin w0 = p(8208)+2 (7 | w0); upper coins need only "no core coin divides".
- Supply/SupplyF: block k has at least (k-1)/1225 - 3 coins at indices 35m+19.
- NumbersF: the Numbers condition is proved (g1 = 60).
- Frozen, Levels: levels with Ramanujan 5 and 7; ETiny is needed only from block 2^(2^(M-4)).
- HypX: `H2_of_hypX`. Open: Bridge, Seed (finite, below 2^60), CondO, HypX (existence), ETiny after a height-3 tower.
- notes/: hypx.md (exact HypX), etiny_levels.md, dead ends and scripts.
All files: standard axioms only. Build order: see the imports (E44 -> E45 -> ... -> HypX).
