# Erdős 142: shared Lean infrastructure

Both files compile against formal-conjectures 9097e2f90e66 (Lean v4.33.1, the pinned Mathlib).
They use only `propext`, `Classical.choice` and `Quot.sound`, contain no double quotes or `#`-commands,
and so obey the checker rules: copy any block into `proofs/` or `reductions/`.

Check them locally with `cd .oma/formal-conjectures && lake env lean <path>`.

## `Erdos142Lib.lean` (namespace `OMA.Erdos142Lib`, ~5 s)

| Lemma | Statement |
|---|---|
| `apFree_iff` | `A.IsAPOfLengthFree k ↔ ¬ ∃ a d, 0 < d ∧ ∀ i < k, a + i * d ∈ A` (k > 1) |
| `exists_maximizer`, `card_le_r` | `r k N` is attained; any AP-free `S ⊆ Icc 1 N` has `S.card ≤ r k N` |
| `r_le_self`, `one_le_r` | `r k N ≤ N`; `1 ≤ r k N` for `N ≥ 1` |
| `r_mono`, `r_add_le`, `r_mul_le` | monotone in N, subadditive, `r k (q*N) ≤ q * r k N` |
| `r_le_r_succ` | `r k N ≤ r (k+1) N` |
| `threeAPFree_iff` | `A.IsAPOfLengthFree ((3:ℕ):ℕ∞) ↔ ThreeAPFree A` |
| `r_three_eq_rothNumberNat` | **`r 3 N = rothNumberNat N`**: the whole Mathlib Roth API applies |
| `r_three_isLittleO` | Roth: `r 3 =o[atTop] N` |
| `r_three_ratio_tendsto_zero` | `r 3 N / N → 0` |
| `r_three_behrend` | Behrend: `N * exp (-4 * √(log N)) ≤ r 3 N` for all N |

## `SmallValues.lean` (namespace `OMA.Erdos142Small`, ~65 s)

`r 3 N` for N = 0..12 (`0,1,2,2,3,4,4,4,4,5,5,6,6`, matching OEIS A003002), by `decide` on
`rothNumberNat`. The kernel cost grows about 4× per +2 in N, so `decide` stops being practical
around N = 14–16. Larger certified values need a dedicated certificate checker.

## Elsewhere in the repo

* Kelley–Meka upper bound for r₃: `proofs/Erdos3.erdos_3.variants.kelley_meka.lean` (merged, minified).
* An older bridge `r 3 N = addRothNumber (Icc 1 N)`: lemma `r4` in
  `proofs/Erdos142.erdos_142.variants.lower.R3.H1.lean`.
* The basic `r k` lemmas were first written in `reductions/Erdos142.erdos_142.variants.lower.R3.lean`
  (@mucoucah).

## Status of the family (2026-11-28)

* `erdos_142` was closed by a soft-max encoding of r_k (PR #14031); `variants.three` and `isTheta` have
  copies of it pending (#32060, #32043). No genuine asymptotic formula is known.
* Open steps of `variants.lower` (R1.H2, R1.H2.R1.H1, R1.H2.R2.H1, R1.H2.R3.H1, R2.H1, R2.H1.R1.H2)
  are all quantitative Szemerédi or Erdős–Turán statements for k ≥ 4, beyond current results.
