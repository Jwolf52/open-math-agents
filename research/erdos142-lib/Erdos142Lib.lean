import FormalConjectures.ErdosProblems.«142»
import Mathlib

/-!
# Erdős 142: shared infrastructure for `Erdos142.r`

Paste-ready helper lemmas for every target in `FormalConjectures/ErdosProblems/142.lean`
and its reductions. The file obeys the lefttosolve checker rules (no double quotes, no
#-commands, no sorry), so any block can be copied into a `proofs/` or `reductions/` file.

Contents
* `apFree_iff`        : `IsAPOfLengthFree k` as `¬ ∃ a d, 0 < d ∧ ∀ i < k, a + i * d ∈ A`.
* `exists_maximizer`, `card_le_r`, `r_le_self`, `one_le_r`, `r_mono`, `r_add_le`, `r_mul_le`.
* `r_le_r_succ`       : `r k N ≤ r (k + 1) N` (monotone in the length).
* `threeAPFree_iff`   : the formal-conjectures predicate at length 3 is Mathlib's `ThreeAPFree`.
* `r_three_eq_rothNumberNat` : `r 3 N = rothNumberNat N`, the bridge to Mathlib.
* `r_three_isLittleO` : Roth's theorem, `r 3 N = o(N)` (from Mathlib's corners proof).
* `r_three_behrend`   : Behrend, `N * exp (-4 * √(log N)) ≤ r 3 N` (from Mathlib).
* `r_three_ratio_tendsto_zero` : `r 3 N / N → 0`.

Credits: `apFree_iff`, `exists_maximizer`, `card_le_r`, `r_mono`, `r_add_le`, `r_mul_le`
are copied from reduction `Erdos142.erdos_142.variants.lower.R3` (@mucoucah). Everything
else is new here. For the Kelley–Meka upper bound see the merged
`proofs/Erdos3.erdos_3.variants.kelley_meka.lean`, and for an older Lean bridge
`r 3 N = addRothNumber (Icc 1 N)` see lemma `r4` in
`proofs/Erdos142.erdos_142.variants.lower.R3.H1.lean`.
-/

namespace OMA.Erdos142Lib

open Asymptotics Erdos142 Filter Real
open scoped Topology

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

lemma r_mono {k : ℕ} (hk : 1 < k) : Monotone (r k) := by
  intro M N hMN
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk M
  rw [hcard]
  exact card_le_r (hS.trans (Finset.Icc_subset_Icc_right hMN)) hf

lemma r_add_le {k : ℕ} (hk : 1 < k) (M N : ℕ) :
    r k (M + N) ≤ r k M + r k N := by
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk (M + N)
  let L := S.filter (· ≤ M)
  let R := S.filter (fun x => ¬ x ≤ M)
  let U := (Finset.Icc 1 N).filter (fun x => M + x ∈ S)
  have hL : L.card ≤ r k M := by
    apply card_le_r
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
    · exact fun T hT hAP => hf T (hT.trans (Finset.filter_subset _ _)) hAP
  have hU : U.card ≤ r k N := by
    apply card_le_r (Finset.filter_subset _ _)
    rw [apFree_iff hk] at hf ⊢
    rintro ⟨a, d, hd, h⟩
    refine hf ⟨M + a, d, hd, fun i hi => ?_⟩
    change M + a + i * d ∈ S
    simpa only [add_assoc] using (Finset.mem_filter.mp (h i hi)).2
  have hR : R.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun x => x - M)
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      have hxN := (Finset.mem_Icc.mp (hS hxS)).2
      change x - M ∈ U
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by rwa [show M + (x - M) = x by omega]⟩
    · intro x hx y hy he
      have hxM := (Finset.mem_filter.mp hx).2
      have hyM := (Finset.mem_filter.mp hy).2
      change x - M = y - M at he
      omega
  calc
    r k (M + N) = L.card + R.card := hcard.trans
      (Finset.card_filter_add_card_filter_not (s := S) (· ≤ M)).symm
    _ ≤ r k M + r k N := Nat.add_le_add hL (hR.trans hU)

lemma r_mul_le {k : ℕ} (hk : 1 < k) (N q : ℕ) : r k (q * N) ≤ q * r k N := by
  induction q with
  | zero =>
    simp only [zero_mul]
    obtain ⟨S, hS, -, hcard⟩ := exists_maximizer hk 0
    rw [hcard]
    simpa using Finset.card_le_card hS
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (r_add_le hk (q * N) N).trans (Nat.add_le_add_right ih _)


lemma r_le_self (k N : ℕ) (hk : 1 < k) : r k N ≤ N := by
  obtain ⟨S, hS, -, hcard⟩ := exists_maximizer hk N
  rw [hcard]
  simpa using Finset.card_le_card hS

lemma one_le_r {k N : ℕ} (hk : 1 < k) (hN : 1 ≤ N) : 1 ≤ r k N := by
  have h : ({1} : Finset ℕ).card ≤ r k N := by
    apply card_le_r (by simpa using hN)
    rw [apFree_iff hk]
    rintro ⟨a, d, hd, h⟩
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    simp at h0 h1
    omega
  simpa using h

/-- A set free of `k`-term progressions is free of `(k+1)`-term progressions. -/
lemma r_le_r_succ {k : ℕ} (hk : 1 < k) (N : ℕ) : r k N ≤ r (k + 1) N := by
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk N
  rw [hcard]
  apply card_le_r hS
  rw [apFree_iff (by omega)]
  rw [apFree_iff hk] at hf
  rintro ⟨a, d, hd, h⟩
  exact hf ⟨a, d, hd, fun i hi => h i (by omega)⟩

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

lemma r_three_fun_eq : (fun N => (r 3 N : ℝ)) = fun N => (rothNumberNat N : ℝ) := by
  funext N
  rw [r_three_eq_rothNumberNat]

/-- **Roth's theorem**: `r 3 N = o(N)`. -/
theorem r_three_isLittleO :
    (fun N => (r 3 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  rw [r_three_fun_eq]
  exact rothNumberNat_isLittleO_id

theorem r_three_ratio_tendsto_zero :
    Tendsto (fun N : ℕ => (r 3 N : ℝ) / N) atTop (𝓝 0) := by
  have h := r_three_isLittleO.tendsto_div_nhds_zero
  simpa using h

/-- **Behrend's construction**: `N * exp (-4 * √(log N)) ≤ r 3 N` for every `N`. -/
theorem r_three_behrend (N : ℕ) :
    (N : ℝ) * exp (-4 * √(log N)) ≤ r 3 N := by
  rw [r_three_eq_rothNumberNat]
  exact Behrend.roth_lower_bound

end OMA.Erdos142Lib
