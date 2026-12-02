import FinMod
import FrozenMod
/-! H2 from the frozen 5-or-7 design (first coin p(8208)+2). ETiny is needed only from block T' on. -/
open Classical A000041.E49 A000041.Frozen
open A000041.E48 (Lb)
open A000041.F0 (W0v)

theorem A000041.H2_of_frozen [Fam] {c : ℕ → ℕ} {K0 g1 T T' : ℕ} {b τ y H B : ℕ → ℕ} {μ : ℕ → ℕ → ℚ}
    (h0 : 0 < K0) (hK : K0 ≤ 2 ^ g1) (hKT : K0 ≤ T) (hB : IsBridge c K0) (hO : CondO K0 b)
    (hF : ∀ i < T, ∀ x ∈ Fam.S i, 5 ∣ x ∨ 7 ∣ x)
    (hL : ∀ k, T ≤ k → ∀ v ∈ Fam.S k, ¬ 5 ∣ v ∧ ¬ 7 ∣ v)
    (hlow : ∀ k, K0 ≤ k → k < T → 2 ^ b (grp k) < W0v)
    (hmid : ∀ k < T', 2 ^ b (grp k) < Lb T)
    (hfar : ∀ k, T' ≤ k → ((Fam.S k).filter fun v => (∃ i < K0, c i ≤ 2 ^ b (grp k) ∧ c i ∣ v) ∨
      ∃ i < k, K0 ≤ i ∧ Tiny b i k ∧ ∃ x ∈ Fam.S i, x ∣ v).card ≤ B k)
    (hZ : Size' c K0 (2 ^ g1) b B τ) (hD : Seed c K0 (2 ^ g1) b) (hN : Numbers' K0 g1 b τ y H μ) :
    OMA.R_oeis_a000041_R1.H2 :=
  A000041.Frozen.H2_of_frozen OMA.finSolution h0 hK hKT hB hO hF hL hlow hmid hfar hZ hD hN
#print axioms A000041.H2_of_frozen
