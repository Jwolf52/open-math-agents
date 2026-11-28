import FormalConjectures.ErdosProblems.«142»
import Mathlib

/-!
# Erdős 142: certified small values of `r 3 N` (OEIS A003002)

`r 3 N` for `N ≤ 12`, proved by `decide` on Mathlib's `rothNumberNat` through the bridge
`r 3 N = rothNumberNat N` (copied from `Erdos142Lib.lean`, self-contained here).
Kernel cost grows about 4x per +2 in N: N = 12 takes about a minute, N = 14 several.
Use these as base cases for scale inequalities such as `r (q * n) ≤ q * r n`.
-/

namespace OMA.Erdos142Small

open Erdos142

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

/-- At length three the formal-conjectures predicate is Mathlib's `ThreeAPFree`. -/
lemma threeAPFree_iff {A : Set ℕ} : A.IsAPOfLengthFree ((3 : ℕ) : ℕ∞) ↔ ThreeAPFree A := by
  rw [apFree_iff (by norm_num)]
  constructor
  · intro hno a ha b hb c hc habc
    by_contra hab
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · refine hno ⟨a, b - a, by omega, fun i hi => ?_⟩
      interval_cases i
      · simpa using ha
      · simpa [show a + (b - a) = b by omega] using hb
      · simpa [show a + 2 * (b - a) = c by omega] using hc
    · refine hno ⟨c, a - b, by omega, fun i hi => ?_⟩
      interval_cases i
      · simpa using hc
      · simpa [show c + (a - b) = b by omega] using hb
      · simpa [show c + 2 * (a - b) = a by omega] using ha
  · rintro hA ⟨a, d, hd, h⟩
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    have h2 := h 2 (by omega)
    simp only [zero_mul, add_zero, one_mul] at h0 h1 h2
    have := hA h0 h1 h2 (by omega)
    omega

/-- The bridge: `Erdos142.r 3` is Mathlib's Roth number `rothNumberNat`. -/
theorem r_three_eq_rothNumberNat (N : ℕ) : r 3 N = rothNumberNat N := by
  have hI : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hroth : addRothNumber (Finset.Icc 1 N) = rothNumberNat N := by
    rw [hI, addRothNumber_Ico]
    simp
  rw [← hroth]
  apply le_antisymm
  · obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer (k := 3) (by norm_num) N
    rw [hcard]
    exact (threeAPFree_iff.mp hf).le_addRothNumber hS
  · obtain ⟨t, ht, hcard, hf⟩ := addRothNumber_spec (Finset.Icc 1 N)
    rw [← hcard]
    exact card_le_r ht (threeAPFree_iff.mpr hf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_three_0 : r 3 0 = 0 := by
  rw [r_three_eq_rothNumberNat]; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_three_1 : r 3 1 = 1 := by
  rw [r_three_eq_rothNumberNat]; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_three_2 : r 3 2 = 2 := by
  rw [r_three_eq_rothNumberNat]; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_three_3 : r 3 3 = 2 := by
  rw [r_three_eq_rothNumberNat]; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_three_4 : r 3 4 = 3 := by
  rw [r_three_eq_rothNumberNat]; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_three_5 : r 3 5 = 4 := by
  rw [r_three_eq_rothNumberNat]; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_three_6 : r 3 6 = 4 := by
  rw [r_three_eq_rothNumberNat]; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_three_7 : r 3 7 = 4 := by
  rw [r_three_eq_rothNumberNat]; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_three_8 : r 3 8 = 4 := by
  rw [r_three_eq_rothNumberNat]; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_three_9 : r 3 9 = 5 := by
  rw [r_three_eq_rothNumberNat]; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_three_10 : r 3 10 = 5 := by
  rw [r_three_eq_rothNumberNat]; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_three_11 : r 3 11 = 6 := by
  rw [r_three_eq_rothNumberNat]; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_three_12 : r 3 12 = 6 := by
  rw [r_three_eq_rothNumberNat]; decide

end OMA.Erdos142Small
