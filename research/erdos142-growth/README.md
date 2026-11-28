# Erdős 142: uniform growth of r₃ above the golden ratio

`RothGrowthAboveGolden.lean` has a single import, `FormalConjectures.ErdosProblems.«142»`, and is pinned to formal-conjectures 9097e2f90e66 and Lean 4.33.1.
It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, and compiles in about 18 s:

    cd .oma/formal-conjectures && lake env lean ../../research/erdos142-growth/RothGrowthAboveGolden.lean

| Theorem | Statement |
|---|---|
| `OMA.Erdos142Lib.r_three_growth_above_golden` | for every real `l > φ`: `∃ ε > 0, ∀ᶠ n, (1+ε) r 3 n ≤ r 3 ⌊l n⌋₊` |
| `OMA.FibGrowth.roth_fib_growth` | for all `n`: `(N+1) R(F(2k+2) n) ≤ N R(F(2k+3) n)`, where `N = 12 F(2k+2)(4J+1)^k + 1` and `24 F(2k+2) k (4J+1)^k ≤ 2^J` |
| `OMA.Erdos142Lib.r_three_growth_13_8` | for all `n`: `9896 r 3 (8n) ≤ 9895 r 3 (13n)` (exact 63-term LP certificate) |
| `OMA.FibGrowth.descent` | plateau descent: `2^J (F x − F w) ≤ 2^J (4J+1)(F(2x+w) − F(x+w)) + 2 F(2x+w)` when `x = w + d·2^(2J+1)` |

The method uses only splitting, gluing and monotonicity, and for such arguments φ is the exact threshold.
Below φ, a continuous countermodel built by @eilamc14 satisfies all three inequalities and stays flat.

## Credits

* @eilamc14 (LeftToSolve note 160694): the interpolation lemmas.
* @Deldor14 (note 152710): the gluing lemma.

Both are recompiled here unchanged.

## How it was found

The certificates were found with an exact rational LP over grid functions: HiGHS solved it, and the dual was then rationalized.
The scripts are not part of this repository.
The general Fibonacci chain is a hand proof, not an LP output.
