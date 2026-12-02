import E49Mod

/-! Frozen design (5 or 7). Allowed coins below block `T` are divisible by 5 or by 7.
Allowed coins from block `T` on are divisible by neither (for example the indices 35m+19).
Then a frozen coin never divides a late coin, and ETiny holds automatically below block `T'`,
where `T'` is the first block for which a block from `T` on is tiny. Only ETiny from `T'` on remains. -/
namespace A000041.Frozen
open Finset Classical
open A000041.E48 (band mem_band Lb Lb_mono)
open A000041.E49 (Fam grp Tiny ETiny IsBridge CondO Size' Seed Numbers' etiny_empty choice_of_parts)
open A000041.F0 (W0v)

variable [Fam]
local notation "SS" => Fam.S

/-- The middle range: no block from `T` on is tiny for a block below `T'`. -/
def Mid (b : ℕ → ℕ) (T T' : ℕ) : Prop := ∀ k i, k < T' → T ≤ i → ¬ Tiny b i k

/-- A size condition that gives `Mid`: the gcd bound below `T'` is less than the start of block `T`. -/
theorem mid_of_size {b : ℕ → ℕ} {T T' : ℕ} (h : ∀ k < T', 2 ^ b (grp k) < Lb T) : Mid b T T' := by
  intro k i hk hi ⟨d, hd, hle⟩
  have h1 := (mem_band.mp (Fam.sub i hd)).1
  have h2 := Lb_mono hi
  have h3 := h k hk
  omega

theorem etiny_frozen {c : ℕ → ℕ} {K0 T T' : ℕ} {b B : ℕ → ℕ} (hKT : K0 ≤ T)
    (hc : ∀ i < K0, c i ∈ SS i)
    (hF : ∀ i < T, ∀ x ∈ SS i, 5 ∣ x ∨ 7 ∣ x)
    (hL : ∀ k, T ≤ k → ∀ v ∈ SS k, ¬ 5 ∣ v ∧ ¬ 7 ∣ v)
    (hlow : ∀ k, K0 ≤ k → k < T → 2 ^ b (grp k) < W0v)
    (hmid : Mid b T T')
    (hfar : ∀ k, T' ≤ k → ((SS k).filter fun v => (∃ i < K0, c i ≤ 2 ^ b (grp k) ∧ c i ∣ v) ∨
      ∃ i < k, K0 ≤ i ∧ Tiny b i k ∧ ∃ x ∈ SS i, x ∣ v).card ≤ B k) :
    ETiny c K0 b B := by
  intro k hk
  by_cases h1 : k < T
  · rw [etiny_empty hc (hlow k hk h1)]; exact Nat.zero_le _
  by_cases h2 : T' ≤ k
  · exact hfar k h2
  push Not at h1 h2
  have e : ((SS k).filter fun v => (∃ i < K0, c i ≤ 2 ^ b (grp k) ∧ c i ∣ v) ∨
      ∃ i < k, K0 ≤ i ∧ Tiny b i k ∧ ∃ x ∈ SS i, x ∣ v) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hvS, hv⟩ := mem_filter.mp hv
    obtain ⟨n5, n7⟩ := hL k h1 v hvS
    have kill : ∀ x, (5 ∣ x ∨ 7 ∣ x) → ¬ x ∣ v := by
      rintro x (h | h) d
      · exact n5 (h.trans d)
      · exact n7 (h.trans d)
    rcases hv with ⟨i, hi, -, d⟩ | ⟨i, -, hKi, ht, x, hx, d⟩
    · exact kill (c i) (hF i (by omega) (c i) (hc i hi)) d
    · by_cases hiT : T ≤ i
      · exact hmid k i h2 hiT ht
      · push Not at hiT
        exact kill x (hF i hiT x hx) d
  rw [e, card_empty]; exact Nat.zero_le _

/-- H2 from the frozen design. ETiny is needed only from block `T'` on. -/
theorem H2_of_frozen (fin : OMA.R_oeis_a000041_R1_H2_R2.H1) {c : ℕ → ℕ} {K0 g1 T T' : ℕ}
    {b τ y H B : ℕ → ℕ} {μ : ℕ → ℕ → ℚ}
    (h0 : 0 < K0) (hK : K0 ≤ 2 ^ g1) (hKT : K0 ≤ T) (hB : IsBridge c K0) (hO : CondO K0 b)
    (hF : ∀ i < T, ∀ x ∈ SS i, 5 ∣ x ∨ 7 ∣ x)
    (hL : ∀ k, T ≤ k → ∀ v ∈ SS k, ¬ 5 ∣ v ∧ ¬ 7 ∣ v)
    (hlow : ∀ k, K0 ≤ k → k < T → 2 ^ b (grp k) < W0v)
    (hmid : ∀ k < T', 2 ^ b (grp k) < Lb T)
    (hfar : ∀ k, T' ≤ k → ((SS k).filter fun v => (∃ i < K0, c i ≤ 2 ^ b (grp k) ∧ c i ∣ v) ∨
      ∃ i < k, K0 ≤ i ∧ Tiny b i k ∧ ∃ x ∈ SS i, x ∣ v).card ≤ B k)
    (hZ : Size' c K0 (2 ^ g1) b B τ) (hD : Seed c K0 (2 ^ g1) b)
    (hN : Numbers' K0 g1 b τ y H μ) : OMA.R_oeis_a000041_R1.H2 :=
  A000041.E49.H2_of_seed fin h0 hK hB hO
    (etiny_frozen hKT hB.1 hF hL hlow (mid_of_size hmid) hfar) hZ hD hN

end A000041.Frozen
