import FrozenMod
import NumbersFMod

/-! Three levels with 5 and 7 only. Level 1 (blocks below T1): 5 divides the coin.
Level 2 (T1 to T2): 5 does not divide the coin, 7 divides it (for example index 5m+4 with 7 | coin).
Level 3 (from T2): neither 5 nor 7 divides the coin (for example index 35m+19).
A coin of a lower level never divides a coin of a higher level. ETiny is needed only from block T3.
With b j = 5(j+1): T1 = 2^63, T2 = 2^M, T3 = 2^(2^(M - 4)) for any M with 4 ≤ M and 5M < 2^62 (for example M = 2^59). Numbers are proved (NumbersF). -/
namespace A000041.Levels
open Finset Classical
open A000041.E48 (band mem_band Lb Lb_mono g_pos)
open A000041.E49 (Fam grp Tiny ETiny IsBridge CondO Size' Seed Numbers' etiny_empty)
open A000041.Frozen (Mid mid_of_size)
open A000041.NumbersF (bF τF yF HF μF numbersF Lg_half Lb_eq)
open A000041.F0 (W0v)

variable [Fam]
local notation "SS" => Fam.S

theorem etiny_levels {c : ℕ → ℕ} {K0 T1 T2 T3 : ℕ} {b B : ℕ → ℕ} (hKT : K0 ≤ T1)
    (hc : ∀ i < K0, c i ∈ SS i)
    (hF1 : ∀ i < T1, ∀ x ∈ SS i, 5 ∣ x)
    (hF2 : ∀ i, T1 ≤ i → i < T2 → ∀ x ∈ SS i, ¬ 5 ∣ x ∧ 7 ∣ x)
    (hF3 : ∀ i, T2 ≤ i → ∀ x ∈ SS i, ¬ 5 ∣ x ∧ ¬ 7 ∣ x)
    (hlow : ∀ k, K0 ≤ k → k < T1 → 2 ^ b (grp k) < W0v)
    (hm1 : Mid b T1 T2) (hm2 : Mid b T2 T3)
    (hfar : ∀ k, T3 ≤ k → ((SS k).filter fun v => (∃ i < K0, c i ≤ 2 ^ b (grp k) ∧ c i ∣ v) ∨
      ∃ i < k, K0 ≤ i ∧ Tiny b i k ∧ ∃ x ∈ SS i, x ∣ v).card ≤ B k) :
    ETiny c K0 b B := by
  intro k hk
  by_cases h1 : k < T1
  · rw [etiny_empty hc (hlow k hk h1)]; exact Nat.zero_le _
  by_cases h3 : T3 ≤ k
  · exact hfar k h3
  push Not at h1 h3
  have e : ((SS k).filter fun v => (∃ i < K0, c i ≤ 2 ^ b (grp k) ∧ c i ∣ v) ∨
      ∃ i < k, K0 ≤ i ∧ Tiny b i k ∧ ∃ x ∈ SS i, x ∣ v) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hvS, hv⟩ := mem_filter.mp hv
    by_cases h2 : k < T2
    · -- level 2: 5 does not divide v
      have n5 := (hF2 k h1 h2 v hvS).1
      rcases hv with ⟨i, hi, -, d⟩ | ⟨i, -, -, ht, x, hx, d⟩
      · exact n5 ((hF1 i (by omega) _ (hc i hi)).trans d)
      · by_cases hi : T1 ≤ i
        · exact hm1 k i h2 hi ht
        · exact n5 ((hF1 i (by omega) x hx).trans d)
    · -- level 3: neither 5 nor 7 divides v
      push Not at h2
      obtain ⟨n5, n7⟩ := hF3 k h2 v hvS
      rcases hv with ⟨i, hi, -, d⟩ | ⟨i, -, -, ht, x, hx, d⟩
      · exact n5 ((hF1 i (by omega) _ (hc i hi)).trans d)
      · by_cases hi2 : T2 ≤ i
        · exact hm2 k i h3 hi2 ht
        · by_cases hi1 : T1 ≤ i
          · exact n7 ((hF2 i hi1 (by omega) x hx).2.trans d)
          · exact n5 ((hF1 i (by omega) x hx).trans d)
  rw [e, card_empty]; exact Nat.zero_le _

/-! ## The size facts for b = bF -/

theorem grp_lt {k E : ℕ} (h : k < 2 ^ E) (hE : 1 ≤ E) : grp k < E := by
  unfold A000041.E49.grp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp; omega
  · exact Nat.log_lt_of_lt_pow (by omega) h

theorem w0_big : 2 ^ 315 < W0v := by decide +kernel

theorem hlowF (K0 : ℕ) : ∀ k, K0 ≤ k → k < 2 ^ 63 → 2 ^ bF (grp k) < W0v := by
  intro k _ hk
  have := grp_lt hk (by norm_num)
  have h : 2 ^ bF (grp k) ≤ 2 ^ 315 := Nat.pow_le_pow_right (by norm_num) (by unfold bF; omega)
  exact h.trans_lt w0_big

/-- `Mid` from sizes: if `5 E < T / 2`, no block from `T` on is tiny for a block below `2 ^ E`. -/
theorem midF (T E : ℕ) (hE : 1 ≤ E) (h : 5 * E < T / 2) : Mid bF T (2 ^ E) := by
  apply mid_of_size
  intro k hk
  have g1 := grp_lt hk hE
  have a1 : 2 ^ bF (grp k) < 2 ^ (T / 2) :=
    Nat.pow_lt_pow_right (by norm_num) (by unfold bF; omega)
  have a2 := Lg_half W0v g_pos T
  rw [← Lb_eq] at a2
  have := g_pos
  nlinarith

theorem mid1 (M : ℕ) (hM : 1 ≤ M) (h : 5 * M < 2 ^ 62) : Mid bF (2 ^ 63) (2 ^ M) :=
  midF _ _ hM (by rw [show (2 : ℕ) ^ 63 / 2 = 2 ^ 62 by norm_num]; exact h)

theorem mid_gen (M : ℕ) (hM : 4 ≤ M) : Mid bF (2 ^ M) (2 ^ (2 ^ (M - 4))) := by
  apply midF _ _ Nat.one_le_two_pow
  obtain ⟨a, rfl⟩ : ∃ a, M = a + 4 := ⟨M - 4, by omega⟩
  rw [show a + 4 - 4 = a by omega, pow_add, Nat.mul_div_assoc _ (by norm_num : 2 ∣ 2 ^ 4)]
  have : 0 < 2 ^ a := by positivity
  have e : 2 ^ 4 / 2 = 8 := by norm_num
  rw [e]
  omega

/-- H2 from the three-level design. Numbers, hlow and the middle ranges are proved.
Open: Bridge, CondO, Seed, Size' (with the allowed sets) and ETiny from block T3 on. -/
theorem H2_of_levels (fin : OMA.R_oeis_a000041_R1_H2_R2.H1) {c : ℕ → ℕ} {K0 M : ℕ} {B : ℕ → ℕ}
    (hM : 4 ≤ M) (hM2 : 5 * M < 2 ^ 62) (h0 : 1 ≤ K0) (hK : K0 ≤ 2 ^ 60) (hB : IsBridge c K0) (hO : CondO K0 bF)
    (hF1 : ∀ i < 2 ^ 63, ∀ x ∈ SS i, 5 ∣ x)
    (hF2 : ∀ i, 2 ^ 63 ≤ i → i < 2 ^ M → ∀ x ∈ SS i, ¬ 5 ∣ x ∧ 7 ∣ x)
    (hF3 : ∀ i, 2 ^ M ≤ i → ∀ x ∈ SS i, ¬ 5 ∣ x ∧ ¬ 7 ∣ x)
    (hfar : ∀ k, 2 ^ (2 ^ (M - 4)) ≤ k →
      ((SS k).filter fun v => (∃ i < K0, c i ≤ 2 ^ bF (grp k) ∧ c i ∣ v) ∨
        ∃ i < k, K0 ≤ i ∧ Tiny bF i k ∧ ∃ x ∈ SS i, x ∣ v).card ≤ B k)
    (hZ : Size' c K0 (2 ^ 60) bF B τF) (hD : Seed c K0 (2 ^ 60) bF) :
    OMA.R_oeis_a000041_R1.H2 :=
  A000041.E49.H2_of_seed fin (by omega) hK hB hO
    (etiny_levels (hK.trans (by norm_num)) hB.1 hF1 hF2 hF3 (hlowF K0) (mid1 M (by omega) hM2) (mid_gen M hM) hfar)
    hZ hD (numbersF K0 h0)

end A000041.Levels
#print axioms A000041.Levels.H2_of_levels
