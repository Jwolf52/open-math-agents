import LevelsMod

/-! The canonical allowed sets of the three-level design, and the existence hypothesis HypX.
Level 1 (k < 2^63): coins divisible by 5. Level 2 (2^63 ≤ k < 2^M): coins divisible by 7, not by 5.
Level 3 (k ≥ 2^M): coins divisible by neither (it contains the indices 35m+19; supply proved).
HypX: every block k with 2^60 ≤ k < 2^M has at least K0 + B k + 2^(grp k - 11) allowed coins.
Any M with 100 ≤ M and 5M < 2^62 is permitted, for example M = 2^59. -/
namespace A000041.HypX
open Finset Classical
open A000041.E48 (band mem_band Lb)
open A000041.E49 (Fam grp Tiny ETiny IsBridge CondO Size' Seed)
open A000041.NumbersF (bF τF)
open A000041.SupplyF (late late_sub supply)

noncomputable def S3 (M k : ℕ) : Finset ℕ :=
  if k < 2 ^ 63 then (band k).filter (5 ∣ ·)
  else if k < 2 ^ M then (band k).filter fun v => ¬ 5 ∣ v ∧ 7 ∣ v
  else late k

theorem S3_sub (M k : ℕ) : S3 M k ⊆ band k := by
  unfold S3; split_ifs
  · exact filter_subset _ _
  · exact filter_subset _ _
  · exact late_sub k

/-- The allowed sets as a family. -/
noncomputable def fam3 (M : ℕ) : Fam := ⟨S3 M, S3_sub M⟩

theorem pow_ge (M n : ℕ) (hn : n ≤ M) : 2 ^ n ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hn

theorem hF1 (M : ℕ) : ∀ i < 2 ^ 63, ∀ x ∈ S3 M i, 5 ∣ x := by
  intro i hi x hx
  unfold S3 at hx; rw [if_pos hi] at hx
  exact (mem_filter.mp hx).2

theorem hF2 (M : ℕ) : ∀ i, 2 ^ 63 ≤ i → i < 2 ^ M → ∀ x ∈ S3 M i, ¬ 5 ∣ x ∧ 7 ∣ x := by
  intro i h1 h2 x hx
  unfold S3 at hx; rw [if_neg (by omega), if_pos h2] at hx
  exact (mem_filter.mp hx).2

theorem hF3 (M : ℕ) (hM : 63 ≤ M) : ∀ i, 2 ^ M ≤ i → ∀ x ∈ S3 M i, ¬ 5 ∣ x ∧ ¬ 7 ∣ x := by
  intro i h2 x hx
  have := pow_ge M 63 hM
  unfold S3 at hx; rw [if_neg (by omega), if_neg (by omega)] at hx
  exact (mem_filter.mp hx).2

/-- The existence hypothesis: enough coins divisible by 5 (level 1), or by 7 and not by 5 (level 2). -/
def HypX (M K0 : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ k, 2 ^ 60 ≤ k → k < 2 ^ M → K0 + B k + τF (grp k) ≤ (S3 M k).card

theorem tau_le (k : ℕ) (hk : 2 ^ 11 ≤ k) : τF (grp k) * 2048 ≤ k := by
  have k0 : k ≠ 0 := by omega
  have hg : 2 ^ grp k ≤ k := Nat.pow_log_le_self 2 k0
  have hg11 : 11 ≤ grp k := Nat.le_log_of_pow_le (by norm_num) hk
  unfold τF
  have : 2 ^ (grp k - 11) * 2048 = 2 ^ grp k := by
    rw [show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_add]; congr 1; omega
  omega

/-- Level 3 needs no hypothesis: the supply of indices 35m+19 is enough if `B k ≤ k / 4096`. -/
theorem size_late (M K0 : ℕ) (B : ℕ → ℕ) (hM : 100 ≤ M) (hK : K0 ≤ 2 ^ 60)
    (hB : ∀ k, 2 ^ M ≤ k → B k ≤ k / 4096)
    (k : ℕ) (hk : 2 ^ M ≤ k) : K0 + B k + τF (grp k) ≤ (S3 M k).card := by
  have p63 := pow_ge M 63 (by omega)
  have p100 := pow_ge M 100 hM
  have e : S3 M k = late k := by unfold S3; rw [if_neg (by omega), if_neg (by omega)]
  rw [e]
  have k100 : 2 ^ 100 ≤ k := p100.trans hk
  have hsup := supply k (by have : 1 ≤ 2 ^ 100 := Nat.one_le_two_pow; omega)
  have hτ := tau_le k ((pow_ge 100 11 (by norm_num)).trans k100)
  have hb' : B k * 4096 ≤ k := by have := Nat.div_mul_le_self k 4096; have := hB k hk; nlinarith
  have r1 : ((τF (grp k) : ℕ) : ℝ) * 2048 ≤ k := by exact_mod_cast hτ
  have r2 : ((B k : ℕ) : ℝ) * 4096 ≤ k := by exact_mod_cast hb'
  have r3 : ((K0 : ℕ) : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hK
  have r4 : (2 : ℝ) ^ 100 ≤ k := by exact_mod_cast k100
  have r6 : (2 : ℝ) ^ 60 + 4 ≤ (2 : ℝ) ^ 100 * (1 / 1225 - 3 / 4096) := by norm_num
  have r5 : ((K0 + B k + τF (grp k) : ℕ) : ℝ) ≤ (late k).card := by
    push_cast
    linarith
  exact_mod_cast r5

/-- H2 from the three-level design with the canonical sets. Open: Bridge, CondO, Seed and the finite
part of Size' (blocks K0 to 2^60), HypX, and ETiny from block 2^(2^(M - 4)) on. -/
theorem H2_of_hypX (fin : OMA.R_oeis_a000041_R1_H2_R2.H1) (M : ℕ) (hM : 100 ≤ M) (hM2 : 5 * M < 2 ^ 62)
    {c : ℕ → ℕ} {K0 : ℕ} {B : ℕ → ℕ} (h0 : 1 ≤ K0) (hK : K0 ≤ 2 ^ 60) :
    letI := fam3 M
    IsBridge c K0 → CondO K0 bF → Seed c K0 (2 ^ 60) bF →
    (∀ k, K0 ≤ k → k < 2 ^ 60 → τF (grp k) ≤ (A000041.E49.rest c K0 bF k).card) →
    HypX M K0 B → (∀ k, 2 ^ M ≤ k → B k ≤ k / 4096) →
    (∀ k, 2 ^ (2 ^ (M - 4)) ≤ k →
      ((Fam.S k).filter fun v => (∃ i < K0, c i ≤ 2 ^ bF (grp k) ∧ c i ∣ v) ∨
        ∃ i < k, K0 ≤ i ∧ Tiny bF i k ∧ ∃ x ∈ Fam.S i, x ∣ v).card ≤ B k) →
    OMA.R_oeis_a000041_R1.H2 := by
  letI := fam3 M
  intro hBr hO hSeed hZ1 hX hB hfar
  refine A000041.Levels.H2_of_levels fin (M := M) (by omega) hM2 h0 hK hBr hO (hF1 M) (hF2 M)
    (hF3 M (by omega)) hfar ⟨hZ1, fun k _ hk => ?_⟩ hSeed
  by_cases h : k < 2 ^ M
  · exact hX k hk h
  · exact size_late M K0 B hM hK hB k (by omega)

end A000041.HypX
#print axioms A000041.HypX.H2_of_hypX
