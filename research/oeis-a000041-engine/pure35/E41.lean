import E40Mod

namespace A000041.E41
open Finset Classical A000041.E39 A000041.E40

/-- A weight that no core weight divides, at least the first upper weight. -/
def Free (v : ℕ) : Prop :=
  (∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2) ∧ (∀ z ∈ A000041.CoreP.Z, ¬ z ∣ v) ∧ u 234 ≤ v

theorem free_of_upper {v : ℕ} (h : Upper v) : Free v := by
  refine ⟨h.1, fun z hz d => ?_, h.2.2⟩
  have one : Nat.gcd z 35 = 1 := Nat.Coprime.of_dvd_left d h.2.1
  have := A000041.CoreP.Z_gcd z hz
  omega

/-- One antichain of free weights with sum in the window below the target. -/
def Sum1 (t : ℕ) : Prop := ∃ s : Finset ℕ, (∀ v ∈ s, Free v) ∧
  (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ x ∣ y) ∧ ∑ v ∈ s, v ≤ t ∧ t ≤ ∑ v ∈ s, v + u 234

/-- Pairs of groups: each payment uses exactly one group of each pair. Differences grow stepwise. -/
def Gadgets (t : ℕ) : Prop := ∃ (n : ℕ) (A B : ℕ → Finset ℕ),
  (∀ i < n, ∀ v ∈ A i ∪ B i, Free v) ∧
  (∀ i < n, ∀ j < n, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j)) ∧
  (∀ i < n, ∀ j < n, ∀ x ∈ A i ∪ B i, ∀ y ∈ A j ∪ B j, x ≠ y → ¬ x ∣ y) ∧
  (∀ i < n, ∑ v ∈ A i, v ≤ ∑ v ∈ B i, v) ∧
  (∀ i < n, (∑ v ∈ B i, v - ∑ v ∈ A i, v) ≤
    u 234 + ∑ j ∈ range i, (∑ v ∈ B j, v - ∑ v ∈ A j, v)) ∧
  ∑ i ∈ range n, ∑ v ∈ A i, v ≤ t ∧ t < u 234 + ∑ i ∈ range n, ∑ v ∈ B i, v

theorem sum1_of_gadgets {t : ℕ} (h : Gadgets t) : Sum1 t := by
  obtain ⟨n, A, B, hf, hdis, ha, hle, hc, hlo, hhi⟩ := h
  let d : ℕ → ℕ := fun i => ∑ v ∈ B i, v - ∑ v ∈ A i, v
  have hd : ∀ i < n, ∑ v ∈ A i, v + d i = ∑ v ∈ B i, v := fun i hi => by
    have := hle i hi; simp only [d]; omega
  have tot : ∑ i ∈ range n, ∑ v ∈ A i, v + ∑ i ∈ range n, d i =
      ∑ i ∈ range n, ∑ v ∈ B i, v := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => hd i (mem_range.mp hi)
  obtain ⟨S, hS, h1, h2⟩ := net (v := d) n hc (t - ∑ i ∈ range n, ∑ v ∈ A i, v) (by omega)
  let C : ℕ → Finset ℕ := fun i => if i ∈ S then B i else A i
  have hC : ∀ i, C i ⊆ A i ∪ B i := by
    intro i
    simp only [C]
    split_ifs
    · exact subset_union_right
    · exact subset_union_left
  have hsum : ∑ v ∈ (range n).biUnion C, v = ∑ i ∈ range n, ∑ v ∈ A i, v + ∑ i ∈ S, d i := by
    rw [sum_biUnion]
    · have e : ∑ i ∈ S, d i = ∑ i ∈ range n, if i ∈ S then d i else 0 := by
        rw [← sum_filter]
        congr 1
        ext i
        simp only [mem_filter]
        exact ⟨fun h => ⟨hS h, h⟩, fun h => h.2⟩
      rw [e, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      simp only [C]
      split_ifs
      · rw [hd i (mem_range.mp hi)]
      · rw [add_zero]
    · intro i hi j hj ne
      exact (hdis i (mem_range.mp hi) j (mem_range.mp hj) ne).mono (hC i) (hC j)
  refine ⟨(range n).biUnion C, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    exact hf i (mem_range.mp hi) v (hC i hvi)
  · intro x hx y hy ne
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    obtain ⟨j, hj, hyj⟩ := mem_biUnion.mp hy
    exact ha i (mem_range.mp hi) j (mem_range.mp hj) x (hC i hxi) y (hC j hyj) ne
  · rw [hsum]; omega
  · rw [hsum]; omega

theorem gadgets_of_chain (h : Chain) (t : ℕ) : Gadgets t := by
  obtain ⟨n, v, hu, hc, ha, ht⟩ := h t
  refine ⟨n, fun _ => ∅, fun i => {v i}, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi x hx
    simp only [empty_union, mem_singleton] at hx
    rw [hx]; exact free_of_upper (hu i hi)
  · intro i hi j hj ne
    simp only [empty_union, disjoint_singleton_left, mem_singleton]
    exact fun e => ha i hi j hj ne (e ▸ dvd_refl _)
  · intro i hi j hj x hx y hy ne
    simp only [empty_union, mem_singleton] at hx hy
    subst hx hy
    exact ha i hi j hj fun e => ne (by rw [e])
  · intro i _; simp
  · intro i hi; simpa using hc i hi
  · simp
  · simpa using ht

theorem H2_of_sum1 (fin : OMA.R_oeis_a000041_R1_H2_R2.H1) (h : ∀ t, Sum1 t) :
    OMA.R_oeis_a000041_R1.H2 := by
  intro n hn
  have utop := u_top
  by_cases low : n ≤ 2 * 2^128 + 60
  · obtain ⟨s, hs, ha, he⟩ := fin n (by omega) low
    exact pack s (fun v hv => (hs v hv).2) ha he
  obtain ⟨t, ht⟩ : ∃ t, A000041.CoreP.LO + t = n :=
    ⟨n - A000041.CoreP.LO, Nat.add_sub_cancel' (A000041.CoreP.LO_le.trans (by omega))⟩
  obtain ⟨s, hs, has, hlo, hhi⟩ := h t
  obtain ⟨c, hcZ, hsum⟩ := A000041.CoreP.Z_cover (t - ∑ v ∈ s, v)
    (by rw [← utop]; exact Nat.sub_le_iff_le_add'.mpr hhi)
  have sep (x) (hx : x ∈ c) (y) (hy : y ∈ s) : x < y := by
    have := A000041.CoreP.Z_lt x (hcZ hx)
    rw [← utop] at this
    exact this.trans_le (hs y hy).2.2
  have dis : Disjoint c s := disjoint_left.mpr fun x hx hy => lt_irrefl x (sep x hx x hy)
  have hw : ∀ v ∈ c ∪ s, ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2 := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact A000041.CoreP.Z_weight v (hcZ h)
    · exact (hs v h).1
  have hac : ∀ x ∈ c ∪ s, ∀ y ∈ c ∪ s, x ≠ y → ¬ x ∣ y := by
    intro x hx y hy ne
    rcases mem_union.mp hx with h | h <;> rcases mem_union.mp hy with g | g
    · exact A000041.CoreP.Z_anti x (hcZ h) y (hcZ g) ne
    · exact (hs y g).2.1 x (hcZ h)
    · intro div
      obtain ⟨_, _, e⟩ := hw y hy
      exact (Nat.not_le_of_lt (sep y g x h)) (Nat.le_of_dvd (by rw [e]; exact Nat.succ_pos _) div)
    · exact has _ h _ g ne
  exact pack (c ∪ s) hw hac (by rw [sum_union dis, hsum]; exact ar2 _ _ _ _ ht hlo)

/-! ## Targets below the total of the checked blocks -/

noncomputable def total (n : ℕ) : ℕ := 
  u 234 + ∑ k ∈ range n, u (234 + k)

theorem sum1_range (ratio : OMA.R_oeis_a000041_R1_H2_R1.H2) (M : ℕ) (hM : M ≤ 2266) (t : ℕ)
    (ht : t < total M) : Sum1 t := by
  refine sum1_of_gadgets ⟨M, fun _ => ∅, fun k => {u (234 + k)}, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi x hx
    simp only [empty_union, mem_singleton] at hx
    rw [hx]
    exact free_of_upper ⟨⟨35 * (234 + i) + 19, by omega, u_def _⟩,
      by rw [u_def]; exact A000041.Rama.coprime_35 _, u_le (by omega)⟩
  · intro i _ j _ ne
    simp only [empty_union, disjoint_singleton_left, mem_singleton]
    intro e
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact absurd e (ne_of_lt (u_lt (by omega)))
    · exact absurd e.symm (ne_of_lt (u_lt (by omega)))
  · intro i hi j hj x hx y hy ne
    simp only [empty_union, mem_singleton] at hx hy
    subst hx hy
    have nij : i ≠ j := fun e => ne (by rw [e])
    rcases lt_or_gt_of_ne nij with lt | lt
    · exact no_div (by omega) lt
    · intro dv
      have h1 := Nat.le_of_dvd (by rw [u_def]; exact Nat.succ_pos _) dv
      have h2 := u_lt (show 234 + j < 234 + i by omega)
      exact absurd h1 (not_le.mpr h2)
  · intro i _; simp
  · have := complete_of_ratio (v := fun k => u (234 + k)) M fun k hk =>
      band_ratio ratio k _ ((mem_single (by omega)).mpr rfl) _ ((mem_single (by omega)).mpr rfl)
    intro i hi; simpa using this i hi
  · simp
  · unfold total at ht; simpa using ht

theorem sum1_small (ratio : OMA.R_oeis_a000041_R1_H2_R1.H2) (t : ℕ) (ht : t < total 2266) :
    Sum1 t := sum1_range ratio 2266 le_rfl t ht

/-- The weakest statement of the ladder: one sum for each target above the checked range. -/
def LargeSum : Prop := ∀ t, total 2266 ≤ t → Sum1 t

theorem H2_of_largeSum (fin : OMA.R_oeis_a000041_R1_H2_R2.H1)
    (ratio : OMA.R_oeis_a000041_R1_H2_R1.H2) (h : LargeSum) : OMA.R_oeis_a000041_R1.H2 :=
  H2_of_sum1 fin fun t => (lt_or_ge t (total 2266)).elim (sum1_small ratio t) (h t)

theorem largeSum_of_gadgets (h : ∀ t, total 2266 ≤ t → Gadgets t) : LargeSum :=
  fun t ht => sum1_of_gadgets (h t ht)

end A000041.E41
