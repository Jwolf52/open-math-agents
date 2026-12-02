import E45Mod

/-! ETiny holds automatically in every block whose gcd bound `2 ^ b (grp k)` is below the
smallest weight `u 234 = p(8209) + 2`: no coin and no Bridge coin is that small. -/
namespace A000041.ETinyLow
open Finset Classical
open A000041.E39 (u)
open A000041.E45

/-- Every coin of every block is at least `u 234`. -/
theorem coin_ge {i x : ℕ} (hx : x ∈ band i) : u 234 ≤ x :=
  (Lb_pos i).trans (mem_band.mp hx).1

/-- Below the threshold the ETiny set is empty. -/
theorem etiny_set_empty (c : ℕ → ℕ) (K0 : ℕ) (b : ℕ → ℕ) (hB : IsBridge c K0) (k : ℕ)
    (hk : 2 ^ b (grp k) < u 234) :
    ((band k).filter fun v => (∃ i < K0, c i ≤ 2 ^ b (grp k) ∧ c i ∣ v) ∨
      ∃ i < k, K0 ≤ i ∧ Tiny b i k ∧ ∃ x ∈ band i, x ∣ v) = ∅ := by
  rw [filter_eq_empty_iff]
  intro v _ h
  rcases h with ⟨i, hi, hc, _⟩ | ⟨i, _, _, ⟨d, hd, hdle⟩, _⟩
  · have := coin_ge (hB.1 i hi)
    omega
  · have := coin_ge hd
    omega

/-- ETiny only for the blocks at or above the threshold. -/
def ETinyHigh (c : ℕ → ℕ) (K0 : ℕ) (b B : ℕ → ℕ) : Prop := ∀ k, K0 ≤ k → u 234 ≤ 2 ^ b (grp k) →
  ((band k).filter fun v => (∃ i < K0, c i ≤ 2 ^ b (grp k) ∧ c i ∣ v) ∨
    ∃ i < k, K0 ≤ i ∧ Tiny b i k ∧ ∃ x ∈ band i, x ∣ v).card ≤ B k

theorem etiny_of_high {c : ℕ → ℕ} {K0 : ℕ} {b B : ℕ → ℕ} (hB : IsBridge c K0)
    (hH : ETinyHigh c K0 b B) : ETiny c K0 b B := by
  intro k hk
  by_cases h : u 234 ≤ 2 ^ b (grp k)
  · exact hH k hk h
  · rw [etiny_set_empty c K0 b hB k (by omega), card_empty]
    exact Nat.zero_le _

theorem choice_of_parts_high {c : ℕ → ℕ} {K0 g1 : ℕ} {b τ y H B : ℕ → ℕ} {μ : ℕ → ℕ → ℚ}
    (h0 : 0 < K0) (hK : K0 ≤ 2 ^ g1) (hB : IsBridge c K0) (hO : CondO K0 b)
    (hT : ETinyHigh c K0 b B) (hZ : Size' c K0 (2 ^ g1) b B τ) (hD : Seed c K0 (2 ^ g1) b)
    (hN : Numbers' K0 g1 b τ y H μ) : Choice :=
  choice_of_parts h0 hK hB hO (etiny_of_high hB hT) hZ hD hN

theorem H2_of_seed_high (fin : OMA.R_oeis_a000041_R1_H2_R2.H1) {c : ℕ → ℕ} {K0 g1 : ℕ}
    {b τ y H B : ℕ → ℕ} {μ : ℕ → ℕ → ℚ}
    (h0 : 0 < K0) (hK : K0 ≤ 2 ^ g1) (hB : IsBridge c K0) (hO : CondO K0 b)
    (hT : ETinyHigh c K0 b B) (hZ : Size' c K0 (2 ^ g1) b B τ) (hD : Seed c K0 (2 ^ g1) b)
    (hN : Numbers' K0 g1 b τ y H μ) : OMA.R_oeis_a000041_R1.H2 :=
  H2_of_seed fin h0 hK hB hO (etiny_of_high hB hT) hZ hD hN

end A000041.ETinyLow
#print axioms A000041.ETinyLow.H2_of_seed_high
