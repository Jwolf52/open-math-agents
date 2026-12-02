import CertW0Mod

namespace A000041.E47
open Finset Classical A000041.E39
open A000041.F0 (W0v core_lt core_ndvd w0_lt_u)

/-- A weight that can follow the core: no core coin divides it, and it is at least w0 = p(8208)+2.
It does NOT need to be coprime to 35. -/
def Upper (v : ℕ) : Prop :=
  (∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2) ∧ (∀ x ∈ A000041.CoreP.Z, ¬ x ∣ v) ∧ W0v ≤ v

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
    exact (core_lt x (hcZ hx)).trans_le (hs y hy).2.2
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

end A000041.E47
#print axioms A000041.E47.H2_of_chain
