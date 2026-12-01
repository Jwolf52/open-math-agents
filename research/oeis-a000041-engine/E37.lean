import Fin2Mod
import E36Mod

namespace A000041.E37
open Finset Classical A000041.E36

theorem st_single : ∀ j ≤ 2266, st j = 234 + j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [st_succ, ih (by omega)]
    have : Nat.sqrt (234 + j) < 50 := by rw [Nat.sqrt_lt]; omega
    rw [Nat.div_eq_of_lt this]
    omega

theorem u_value {k : ℕ} (hk : k < A000041.Fin1.values.length) :
    u (234 + k) = A000041.Fin1.values[k] :=
  (u_def (234 + k)).trans (A000041.Fin1.value_eq k hk)

theorem mem_clean {k v : ℕ} (hk : k < 2266) : v ∈ clean k ↔ v = u (234 + k) := by
  have hl : k < A000041.Fin1.values.length := by rw [A000041.Fin1.len]; exact hk
  have b : ∀ w, w ∈ band k ↔ w = u (234 + k) := by
    intro w
    rw [mem_band, st_single k (by omega), st_single (k + 1) (by omega)]
    constructor
    · rintro ⟨m, h1, h2, rfl⟩
      rw [show m = 234 + k by omega]
    · rintro rfl
      exact ⟨234 + k, by omega, by omega, rfl⟩
  unfold clean
  rw [mem_filter, b]
  constructor
  · exact fun h => h.1
  · rintro rfl
    refine ⟨rfl, ?_⟩
    rw [u_value hl]
    exact A000041.Fin2.core hl

theorem no_div {i k : ℕ} (hk : k < 2266) (hik : i < k) : ¬ u (234 + i) ∣ u (234 + k) := by
  have hl : k < A000041.Fin1.values.length := by rw [A000041.Fin1.len]; exact hk
  rw [u_value hl, u_value (hik.trans hl)]
  exact A000041.Fin2.pairs hl hik

/-- What is left of the divisibility statement: only conditions that involve a block from 2266 on
(indices from 87519). -/
def Tail : Prop :=
  (∀ k, 2266 ≤ k → (clean k).Nonempty ∧
    2 * ((clean k).filter fun v => ∃ i < k, k < (k - i)^2 ∧ ∃ x ∈ clean i, x ∣ v).card ≤
    (clean k).card) ∧
  ∀ n, ∀ k < n, ∑ i ∈ ((range n).erase k).filter
      (fun i => (max i k - min i k)^2 ≤ max i k ∧ 2266 ≤ max i k),
    (((clean i ×ˢ clean k).filter fun p => p.1 ∣ p.2 ∨ p.2 ∣ p.1).card : ℚ) /
      ((clean i).card * (clean k).card) ≤ 1 / 16

theorem divisibility_of_tail (h : Tail) : Divisibility := by
  constructor
  · intro k
    by_cases hk : 2266 ≤ k
    · exact h.1 k hk
    · have hk' : k < 2266 := by omega
      refine ⟨⟨u (234 + k), (mem_clean hk').mpr rfl⟩, ?_⟩
      have : ((clean k).filter fun v => ∃ i < k, k < (k - i)^2 ∧ ∃ x ∈ clean i, x ∣ v) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨h1, i, hi, _, x, hx, d⟩ := mem_filter.mp hv
        rw [mem_clean hk'] at h1
        rw [mem_clean (hi.trans hk')] at hx
        rw [h1, hx] at d
        exact no_div hk' hi d
      rw [this]; simp
  · intro n k hk
    refine le_trans (le_of_eq ?_) (h.2 n k hk)
    symm
    apply sum_subset
    · intro i hi
      obtain ⟨h1, h2, _⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨h1, h2⟩
    · intro i hi hn
      obtain ⟨h1, h2⟩ := mem_filter.mp hi
      have hm : max i k < 2266 := by
        by_contra hc
        exact hn (mem_filter.mpr ⟨h1, h2, by omega⟩)
      have hi' : i < 2266 := lt_of_le_of_lt (le_max_left _ _) hm
      have hk' : k < 2266 := lt_of_le_of_lt (le_max_right _ _) hm
      have ne : i ≠ k := ne_of_mem_erase h1
      have pos : ∀ m, 0 < u m := fun m => by rw [u_def]; exact Nat.succ_pos _
      have : ((clean i ×ˢ clean k).filter fun p => p.1 ∣ p.2 ∨ p.2 ∣ p.1) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro ⟨x, y⟩ hp
        obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
        obtain ⟨hx, hy⟩ := mem_product.mp hp1
        rw [mem_clean hi'] at hx
        rw [mem_clean hk'] at hy
        simp only at hp2 hx hy
        subst hx hy
        rcases lt_or_gt_of_ne ne with lt | lt
        · have hlt := u_lt (show 234 + i < 234 + k by omega)
          rcases hp2 with d | d
          · exact no_div hk' lt d
          · exact absurd (Nat.le_of_dvd (pos _) d) (not_le.mpr hlt)
        · have hlt := u_lt (show 234 + k < 234 + i by omega)
          rcases hp2 with d | d
          · exact absurd (Nat.le_of_dvd (pos _) d) (not_le.mpr hlt)
          · exact no_div hi' lt d
      rw [this]; simp

theorem H2_of_tail (ratio : OMA.R_oeis_a000041_R1_H2_R1.H2) (h : Tail) :
    OMA.R_oeis_a000041_R1.H2 := H2_of_divisibility ratio (divisibility_of_tail h)

end A000041.E37
#print axioms A000041.E37.H2_of_tail
