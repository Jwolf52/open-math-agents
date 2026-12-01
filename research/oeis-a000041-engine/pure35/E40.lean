import E39Mod

namespace A000041.E40
open Finset Classical A000041.E39

/-- A weight that can follow the core: coprime to 35 and at least the first upper weight. -/
def Upper (v : ℕ) : Prop :=
  (∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2) ∧ v.Coprime 35 ∧ u 234 ≤ v

/-- For each target, a finite antichain of upper weights whose subset sums have no large gap, and
whose total passes the target. No blocks, no density, no infinite sequence. -/
def Chain : Prop := ∀ t : ℕ, ∃ (n : ℕ) (v : ℕ → ℕ),
  (∀ k < n, Upper (v k)) ∧ (∀ k < n, v k ≤ u 234 + ∑ i ∈ range k, v i) ∧
  (∀ i < n, ∀ j < n, i ≠ j → ¬ v i ∣ v j) ∧ t < u 234 + ∑ i ∈ range n, v i

theorem H2_of_chain (fin : OMA.R_oeis_a000041_R1_H2_R2.H1) (h : Chain) :
    OMA.R_oeis_a000041_R1.H2 := by
  intro n hn
  have utop := u_top
  by_cases low : n ≤ 2 * 2^128 + 60
  · obtain ⟨s, hs, ha, he⟩ := fin n (by omega) low
    exact pack s (fun v hv => (hs v hv).2) ha he
  obtain ⟨t, ht⟩ : ∃ t, A000041.CoreP.LO + t = n :=
    ⟨n - A000041.CoreP.LO, Nat.add_sub_cancel' (A000041.CoreP.LO_le.trans (by omega))⟩
  obtain ⟨N, v, hu, hc, ha, htop⟩ := h t
  obtain ⟨s0, hs0, hlo, hhi⟩ := net N hc t htop
  have lt {i} (hi : i ∈ s0) : i < N := mem_range.mp (hs0 hi)
  have inj : Set.InjOn v (s0 : Set ℕ) := by
    intro i hi j hj e
    by_contra ne
    exact ha i (lt hi) j (lt hj) ne (e ▸ dvd_refl _)
  have tot : ∑ x ∈ s0.image v, x = ∑ i ∈ s0, v i := sum_image inj
  rw [← tot] at hlo hhi
  have hs : ∀ y ∈ s0.image v, Upper y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact hu i (lt hi)
  have has : ∀ x ∈ s0.image v, ∀ y ∈ s0.image v, x ≠ y → ¬ x ∣ y := by
    intro x hx y hy ne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact ha i (lt hi) j (lt hj) fun e => ne (by rw [e])
  generalize s0.image v = s at *
  obtain ⟨c, hcZ, hsum⟩ := A000041.CoreP.Z_cover (t - ∑ v ∈ s, v)
    (by rw [← utop]; exact ar1 _ _ _ hhi)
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
    · intro div
      have one : Nat.gcd x 35 = 1 := Nat.Coprime.of_dvd_left div (hs y g).2.1
      have := A000041.CoreP.Z_gcd x (hcZ h)
      omega
    · intro div
      obtain ⟨_, _, e⟩ := hw y hy
      exact (Nat.not_le_of_lt (sep y g x h)) (Nat.le_of_dvd (by rw [e]; exact Nat.succ_pos _) div)
    · exact has _ h _ g ne
  exact pack (c ∪ s) hw hac (by rw [sum_union dis, hsum]; exact ar2 _ _ _ _ ht hlo)

/-! ## From one unblocked weight in each block -/

/-- One weight of each block from 2266 on has no divisor in the lower blocks that are not near. -/
def Unblocked : Prop := ∀ k, 2266 ≤ k →
  ∃ v ∈ band k, ∀ i < k, ¬ Near i k → ∀ x ∈ band i, ¬ x ∣ v

theorem unblocked_of_far (h : Far) : Unblocked := by
  intro k hk
  by_contra hn
  push Not at hn
  have e : ((band k).filter fun v => ∃ i < k, ¬ Near i k ∧ ∃ x ∈ band i, x ∣ v) = band k := by
    refine filter_true_of_mem fun v hv => ?_
    obtain ⟨i, hi, hf, x, hx, d⟩ := hn v hv
    exact ⟨i, hi, hf, x, hx, d⟩
  have := h k hk
  rw [e] at this
  have := card_pos.mpr (band_nonempty k)
  omega

/-- A choice of one weight from each block without a dividing pair. Only chosen weights count. -/
def Choice : Prop := ∀ n, ∃ v : ℕ → ℕ, (∀ k < n, v k ∈ band k) ∧
  ∀ i k, i < k → k < n → ¬ v i ∣ v k

theorem choice_of_unblocked (ratio : OMA.R_oeis_a000041_R1_H2_R1.H2) (h : Unblocked) : Choice := by
  have ex : ∀ k, ∃ v ∈ band k, ∀ i < k, ∀ x ∈ band i, ¬ x ∣ v := by
    intro k
    by_cases hk : 2266 ≤ k
    · obtain ⟨v, hv, hd⟩ := h k hk
      refine ⟨v, hv, fun i hi x hx => ?_⟩
      by_cases hn : Near i k
      · exact near_no_div ratio hi hn x hx v hv
      · exact hd i hi hn x hx
    · have hk' : k < 2266 := by omega
      refine ⟨u (234 + k), (mem_single hk').mpr rfl, fun i hi x hx => ?_⟩
      rw [(mem_single (hi.trans hk')).mp hx]
      exact no_div hk' hi
  choose v hv hd using ex
  exact fun n => ⟨v, fun k _ => hv k, fun i k hik _ => hd k i hik (v i) (hv i)⟩

theorem chain_of_choice (ratio : OMA.R_oeis_a000041_R1_H2_R1.H2) (h : Choice) : Chain := by
  intro t
  obtain ⟨v, hv, hd⟩ := h (t + 1)
  have pos : ∀ k < t + 1, 1 ≤ v k := by
    intro k hk
    obtain ⟨m, _, _, e⟩ := mem_band.mp (hv k hk)
    rw [← e, u_def]; omega
  have v0 : v 0 = u 234 := (mem_single (k := 0) (by norm_num)).mp (hv 0 (by omega))
  refine ⟨t + 1, v, fun k hk => ?_, ?_, fun i hi j hj ne => ?_, ?_⟩
  · obtain ⟨m, hm, _, e⟩ := mem_band.mp (hv k hk)
    rw [← e]
    exact ⟨⟨35 * m + 19, by omega, u_def m⟩, by rw [u_def]; exact A000041.Rama.coprime_35 m,
      u_le ((st_ge k).trans hm)⟩
  · rw [← v0]
    exact complete_of_ratio (t + 1) fun k hk =>
      band_ratio ratio k _ (hv k (by omega)) _ (hv (k + 1) hk)
  · rcases lt_or_gt_of_ne ne with lt | lt
    · exact hd i j lt hj
    · intro d
      have := Nat.le_of_dvd (pos j hj) d
      have := band_lt j i lt _ (hv j hj) _ (hv i hi)
      omega
  · have : ∑ i ∈ range (t + 1), 1 ≤ ∑ i ∈ range (t + 1), v i :=
      sum_le_sum fun i hi => pos i (mem_range.mp hi)
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at this
    omega

theorem H2_of_choice (fin : OMA.R_oeis_a000041_R1_H2_R2.H1)
    (ratio : OMA.R_oeis_a000041_R1_H2_R1.H2) (h : Choice) : OMA.R_oeis_a000041_R1.H2 :=
  H2_of_chain fin (chain_of_choice ratio h)

theorem H2_of_unblocked (fin : OMA.R_oeis_a000041_R1_H2_R2.H1)
    (ratio : OMA.R_oeis_a000041_R1_H2_R1.H2) (h : Unblocked) : OMA.R_oeis_a000041_R1.H2 :=
  H2_of_choice fin ratio (choice_of_unblocked ratio h)

end A000041.E40
