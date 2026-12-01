import CoreP2Mod
import W0
import W1
import W2
import W3
import W4
import W5
import W6
import W7
import W8
import W9
import W10
import W11
import W12
import W13
import W14
import W15
import W16
import W17
import W18
import W19
import W20
import W21
import W22
import W23
import W24
import W25
import W26
import W27
import W28
import W29
import W30
import W31

namespace A000041.CoreP
open A000041.PT A000041.Core

def LO : ℕ := 281572075967158739417146

theorem cov_step {l : List ℕ} {a w x y : ℕ} (h : Cov l a w) (hxy : x ≤ y) (hy : y ≤ x + w + 1) :
    Cov (l ++ [x, y]) (a + x) (w + (y - x)) := by
  intro n h1 h2
  by_cases c : n ≤ a + x + w
  · obtain ⟨s, hs, e⟩ := h (n - x) (by omega) (by omega)
    exact ⟨s ++ [x], hs.append (by simp),
      by rw [List.sum_append, e]; simp; omega⟩
  · obtain ⟨s, hs, e⟩ := h (n - y) (by omega) (by omega)
    exact ⟨s ++ [y], hs.append (by simp), by rw [List.sum_append, e]; simp; omega⟩

def climb : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | a, w, [] => Nat.beq a LO && Nat.ble A000041.Core.top w
  | a, w, s :: t => Nat.ble s.1 s.2 && Nat.ble s.2 (s.1 + w + 1) &&
      force (a + s.1) fun a' => force (w + (s.2 - s.1)) fun w' => climb a' w' t

theorem climb_cov (t : List (ℕ × ℕ)) : ∀ (l : List ℕ) (a w : ℕ), Cov l a w → climb a w t = true →
    Cov (l ++ flat t) LO A000041.Core.top := by
  induction t with
  | nil =>
    intro l a w h e
    simp only [climb, Bool.and_eq_true] at e
    have e1 := Nat.eq_of_beq_eq_true e.1
    have e2 := Nat.le_of_ble_eq_true e.2
    simp only [flat, List.append_nil]
    subst e1
    intro n h1 h2
    exact h n h1 (h2.trans (Nat.add_le_add_left e2 _))
  | cons s t ih =>
    intro l a w h e
    simp only [climb, force_eq, Bool.and_eq_true] at e
    obtain ⟨⟨e1, e2⟩, e3⟩ := e
    have e1 := Nat.le_of_ble_eq_true e1
    have e2 := Nat.le_of_ble_eq_true e2
    simp only [flat]
    cases hb : Nat.beq s.1 0
    · have := ih (l ++ [s.1, s.2]) _ _ (cov_step h e1 e2) e3
      rw [List.append_assoc] at this
      exact this
    · have z := Nat.eq_of_beq_eq_true hb
      rw [z] at e2 e3
      have := ih (l ++ [s.2]) _ _ (cov_append h (by omega)) (by simpa using e3)
      rw [List.append_assoc] at this
      exact this

set_option maxRecDepth 100000 in
theorem climb_true : climb tgt 268435455 steps = true := by decide +kernel

theorem ar (T n w : ℕ) (h1 : T ≤ n) (h2 : n ≤ T + w) : n - T ≤ w ∧ T + (n - T) = n := by omega

theorem all_win : ∀ j < 32, win j = true := by
  intro j hj
  interval_cases j
  · exact w0
  · exact w1
  · exact w2
  · exact w3
  · exact w4
  · exact w5
  · exact w6
  · exact w7
  · exact w8
  · exact w9
  · exact w10
  · exact w11
  · exact w12
  · exact w13
  · exact w14
  · exact w15
  · exact w16
  · exact w17
  · exact w18
  · exact w19
  · exact w20
  · exact w21
  · exact w22
  · exact w23
  · exact w24
  · exact w25
  · exact w26
  · exact w27
  · exact w28
  · exact w29
  · exact w30
  · exact w31

theorem bk_eq : bk = 8388608 := rfl

theorem ar2 (n j r : ℕ) (T B : ℕ) (h : T ≤ n) (e : j * B + r = n - T) : T + j * B + r = n := by
  omega

theorem base : Cov (left ++ right) tgt 268435455 := by
  intro n h1 h2
  obtain ⟨g1, _⟩ := ar tgt n 268435455 h1 h2
  have hm : (n - tgt) % bk < 8388608 := by rw [← bk_eq]; exact Nat.mod_lt _ (by rw [bk_eq]; norm_num)
  have hj : (n - tgt) / bk < 32 := by
    rw [bk_eq]
    generalize n - tgt = d at g1 ⊢
    omega
  obtain ⟨s, hs, e⟩ := win_sound (all_win _ hj) _ hm
  refine ⟨s, hs, e.trans (ar2 n _ _ tgt bk h1 ?_)⟩
  rw [Nat.mul_comm]; exact Nat.div_add_mod _ _

theorem full : Cov values LO A000041.Core.top := climb_cov steps _ _ _ base climb_true

noncomputable def Z : Finset ℕ := values.toFinset

theorem Z_weight : ∀ v ∈ Z, ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2 := by
  intro v hv
  obtain ⟨p, hp, e⟩ := in_table v (List.mem_toFinset.mp hv)
  exact ⟨p.1, (small p hp).1, by rw [table_eq p hp, e]⟩

theorem Z_lt : ∀ v ∈ Z, v < A000041.Core.top := by
  intro v hv
  obtain ⟨p, hp, e⟩ := in_table v (List.mem_toFinset.mp hv)
  have := A000041.Rama.a_strictMono (i := p.1) (j := 8209) (small p hp).1 (small p hp).2
  rw [← A000041.Core.values_facts.2, ← e, ← table_eq p hp]
  exact Nat.add_lt_add_right this 2

theorem Z_anti : ∀ u ∈ Z, ∀ v ∈ Z, u ≠ v → ¬ u ∣ v := fun u hu v hv =>
  anti u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv)

theorem Z_gcd : ∀ u ∈ Z, 1 < Nat.gcd u 35 := fun u hu => gcd35 u (List.mem_toFinset.mp hu)

theorem Z_cover (r : ℕ) (hr : r ≤ A000041.Core.top) : ∃ s ⊆ Z, ∑ x ∈ s, x = LO + r := by
  obtain ⟨s, hs, e⟩ := full (LO + r) (Nat.le_add_right _ _) (Nat.add_le_add_left hr _)
  refine ⟨s.toFinset, fun x hx => List.mem_toFinset.mpr (hs.subset (List.mem_toFinset.mp hx)), ?_⟩
  exact (List.sum_toFinset id (nodup.sublist hs)).trans (by simpa using e)

theorem LO_le : LO ≤ 2 ^ 128 := by decide +kernel

end A000041.CoreP
#print axioms A000041.CoreP.Z_cover
