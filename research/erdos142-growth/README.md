# Erdős 142: uniform growth of r₃ above, and just below, the golden ratio

`RothGrowthAboveGolden.lean` has a single import, `FormalConjectures.ErdosProblems.«142»`, and is pinned to formal-conjectures 9097e2f90e66 and Lean 4.33.1.
It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, and compiles in about 18 s:

    cd .oma/formal-conjectures && lake env lean ../../research/erdos142-growth/RothGrowthAboveGolden.lean

| Theorem | Statement |
|---|---|
| `OMA.Erdos142Lib.r_three_growth_above_golden` | for every real `l > φ`: `∃ ε > 0, ∀ᶠ n, (1+ε) r 3 n ≤ r 3 ⌊l n⌋₊` |
| `OMA.FibGrowth.roth_fib_growth` | for all `n`: `(N+1) R(F(2k+2) n) ≤ N R(F(2k+3) n)`, where `N = 12 F(2k+2)(4J+1)^k + 1` and `24 F(2k+2) k (4J+1)^k ≤ 2^J` |
| `OMA.Erdos142Lib.r_three_growth_below_golden` | `∃ l < φ, ∃ ε > 0, ∀ᶠ n, (1+ε) r 3 n ≤ r 3 ⌊l n⌋₊` |
| `OMA.FibGrowth.roth_growth_below_golden` | for every real `l > F(462)/F(461)`, which is below φ by about 10⁻¹⁹²: `∃ ε > 0, ∀ᶠ n, (1+ε) R(n) ≤ R(⌊l n⌋₊)` |
| `OMA.Erdos142Lib.r_three_growth_below_golden_117` | for every real `l > F(118)/F(117)`, which is below φ by about 3·10⁻⁴⁹: `∃ ε > 0, ∀ᶠ n, (1+ε) r 3 n ≤ r 3 ⌊l n⌋₊` |
| `SeedCount.sphere_seed` | `2^58 + 1 ≤ R((71^13+1)/2)`: radix-71 digits below 36 with Σ(2vᵢ−35)² = 5485 |
| `SeedCount.card_sphere` | that layer has exactly 387740249305636864 words; the kernel computes this, in about 45 s |
| `OMA.FibGrowth.roth_mul` | the no-carry product `R(m) R(n) ≤ R((2m−1) n)` |
| `OMA.FibGrowth.behrend_seed` | `2^230 + 1 ≤ R(2^317)`, from Mathlib's Behrend bound |
| `OMA.Erdos142Lib.r_three_growth_13_8` | for all `n`: `9896 r 3 (8n) ≤ 9895 r 3 (13n)` (exact 63-term LP certificate) |
| `OMA.FibGrowth.descent` | plateau descent: `2^J (F x − F w) ≤ 2^J (4J+1)(F(2x+w) − F(x+w)) + 2 F(2x+w)` when `x = w + d·2^(2J+1)` |

Above φ the method uses only splitting, gluing and monotonicity, and for such arguments φ is the exact threshold.
Below φ, a continuous countermodel built by @eilamc14 satisfies all three inequalities and stays flat.

Below φ, the same descent runs on the levels `[F(2j+1)u, F(2j+2)u]` down to `[u,u]`.
Splitting then gives roughly `R(F(461)u) ≲ 2^230 R(u)`.
A seed contradicts this: the no-carry product with Behrend's set gives `R(2^317) > 2^230`, and `2·2^317 − 1 ≤ F(461)`.

A sharper seed brings the level down to K = 58: the sphere layer in 13 radix-71 digits, of size 3.88·10¹⁷ > 2⁵⁸, with `2m − 1 = 71¹³ ≤ F(117)`.
It has no carries (digits below 36), and it has no 3-term progressions by strict convexity.
Its exact size is a polynomial coefficient that the kernel computes itself, without `native_decide`.

## Credits

* @eilamc14 (LeftToSolve note 160694): the interpolation lemmas.
* @Deldor14 (note 152710): the gluing lemma.

Both are recompiled here unchanged.

## How it was found

The certificates were found with an exact rational LP over grid functions: HiGHS solved it, and the dual was then rationalized.
The scripts are not part of this repository.
The general Fibonacci chain is a hand proof, not an LP output.
