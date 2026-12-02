import E49Mod
import SupplyFMod

/-! Numbers for the golden blocks from w0 = p(8208)+2, proved for every family of allowed sets.
b j = 5(j+1), τ j = 2^(j-11), y j = 2^j/2, H j = 2^(j+1)+320, and g1 = 60. -/
namespace A000041.NumbersF
open Finset Classical
open A000041.E48 (Lb Lg Lg_ge Lg_lt band mem_band g_pos)
open A000041.E49 (Fam grp Numbers')
open A000041.F0 (W0v)
open A000041.SupplyF (Lg_le_two)

def bF (j : ℕ) : ℕ := 5 * (j + 1)
def τF (j : ℕ) : ℕ := 2 ^ (j - 11)
def yF (j : ℕ) : ℕ := 2 ^ j / 2
def HF (j : ℕ) : ℕ := 2 ^ (j + 1) + 320
def RF (j g : ℕ) : ℕ := 2 ^ (g - j + 3)
noncomputable def μF (j g : ℕ) : ℚ :=
  if 3 * j ≤ 2 * g then (2 ^ j : ℚ) / τF g else (RF j g : ℚ) / τF j

/-! ## Sizes of the blocks -/

theorem Lg_two (g k : ℕ) (hg : 0 < g) : 2 * Lg g k ≤ Lg g (k + 2) := by
  show 2 * Lg g k ≤ Lg g (k + 1) + Lg g k
  have := (Lg_lt g hg k).le; omega

theorem Lg_half (g : ℕ) (hg : 0 < g) (k : ℕ) : 2 ^ (k / 2) * g ≤ Lg g k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [Lg_ge]
    | 1 => simpa using Lg_ge g 1
    | k + 2 =>
      have h1 := ih k (by omega)
      have h2 := Lg_two g k hg
      rw [show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ]
      nlinarith

theorem Lg_dbl (g : ℕ) (k : ℕ) : Lg g (k + 1) ≤ 2 ^ k * (g + 1) := by
  induction k with
  | zero => show g + 1 ≤ 1 * (g + 1); omega
  | succ k ih =>
    have := Lg_le_two g (k + 1) (by omega)
    rw [pow_succ]; nlinarith

theorem w0_le : W0v + 1 ≤ 2 ^ 320 := by decide +kernel

theorem Lb_eq (k : ℕ) : Lb k = Lg W0v k := rfl

/-! ## Arithmetic -/

theorem pow_big (c : ℕ) (hc : 16 ≤ c) : 15 * c + 390 ≤ 2 ^ c := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ c hc ih => rw [pow_succ]; omega

theorem part_ineq (j g : ℕ) (hjg : j < g) (hg : 60 ≤ g) (h : ¬ 3 * j ≤ 2 * g) :
    HF g + bF j * ((RF j g + 1) * RF j g / 2) ≤ yF j * (RF j g + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, g = j + e := ⟨g - j, by omega⟩
  have he : 3 * e < j + e := by omega
  have hR : RF j (j + e) = 2 ^ (e + 3) := by unfold RF; congr 1; omega
  have hy : yF j = 2 ^ (j - 1) := by
    unfold yF
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]; rfl
  rw [hR, hy]
  set R := 2 ^ (e + 3) with hRdef
  have R1 : 1 ≤ R := Nat.one_le_two_pow
  have hRR : (R + 1) * R / 2 ≤ R * R := Nat.div_le_of_le_mul (by nlinarith)
  have hsq : R * R = 2 ^ (2 * e + 6) := by rw [hRdef, ← pow_add]; congr 1; omega
  have hyR : 2 ^ (j - 1) * R = 2 ^ (j + e + 2) := by rw [hRdef, ← pow_add]; congr 1; omega
  -- c = g + 1 - (2e + 6)
  obtain ⟨c, hc⟩ : ∃ c, j + e + 1 = 2 * e + 6 + c := ⟨j + e + 1 - (2 * e + 6), by omega⟩
  have hc16 : 16 ≤ c := by omega
  have hgc : j + e ≤ 3 * c + 13 := by omega
  have key : 5 * (j + e + 1) + 320 ≤ 2 ^ c := by have := pow_big c hc16; omega
  have hg1 : 2 ^ (j + e + 1) = 2 ^ (2 * e + 6) * 2 ^ c := by rw [hc, pow_add]
  have hg2 : 2 ^ (j + e + 2) = 2 * 2 ^ (j + e + 1) := by rw [pow_succ]; ring
  have hb : bF j ≤ 5 * (j + e + 1) := by unfold bF; omega
  have hP : 1 ≤ 2 ^ (2 * e + 6) := Nat.one_le_two_pow
  have t1 : bF j * ((R + 1) * R / 2) ≤ 5 * (j + e + 1) * 2 ^ (2 * e + 6) := by
    rw [← hsq]; exact Nat.mul_le_mul hb hRR
  have t2 : 5 * (j + e + 1) * 2 ^ (2 * e + 6) + 320 ≤ 2 ^ (j + e + 1) := by
    rw [hg1]; nlinarith
  have t3 : 2 ^ (j + e + 2) ≤ 2 ^ (j - 1) * (R + 1) := by rw [← hyR]; nlinarith
  unfold HF
  rw [show j + e + 1 = j + e + 1 from rfl] at t2
  omega

/-! ## Sums -/

theorem tauF_inv (j : ℕ) (hj : 11 ≤ j) : (1 : ℚ) / (τF j : ℚ) = 2 ^ 11 * (1 / 2) ^ j := by
  unfold τF
  obtain ⟨i, rfl⟩ : ∃ i, j = 11 + i := ⟨j - 11, by omega⟩
  rw [show 11 + i - 11 = i by omega, pow_add]
  push_cast
  field_simp
  rw [← mul_pow]; norm_num

theorem tail_le (g G : ℕ) (hg : 18 ≤ g) : ∑ j ∈ Ico g G, (1 : ℚ) / (τF j : ℚ) ≤ 1 / 64 := by
  have e : ∑ j ∈ Ico g G, (1 : ℚ) / (τF j : ℚ) = 2 ^ 11 * ∑ j ∈ Ico g G, (1 / 2 : ℚ) ^ j := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => tauF_inv j (by have := (mem_Ico.mp hj).1; omega)
  rw [e]
  have h1 := geom_sum_Ico_le_of_lt_one (x := (1 / 2 : ℚ)) (m := g) (n := G) (by norm_num) (by norm_num)
  have h2 : (1 / 2 : ℚ) ^ g ≤ (1 / 2) ^ 18 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hg
  have h3 : (2 : ℚ) ^ 11 * ((1 / 2) ^ 18 / (1 - 1 / 2)) = 1 / 64 := by norm_num
  calc (2 : ℚ) ^ 11 * ∑ j ∈ Ico g G, (1 / 2 : ℚ) ^ j ≤ 2 ^ 11 * ((1 / 2) ^ g / (1 - 1 / 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 2 ^ 11 * ((1 / 2) ^ 18 / (1 - 1 / 2)) := by gcongr
    _ = 1 / 64 := h3

theorem part1 (g : ℕ) (hg : 60 ≤ g) :
    ∑ j ∈ range (2 * g / 3 + 1), μF j g ≤ 1 / 256 := by
  set m := 2 * g / 3
  have e : ∀ j ∈ range (m + 1), μF j g = (2 : ℚ) ^ j / (2 : ℚ) ^ (g - 11) := by
    intro j hj
    have := mem_range.mp hj
    unfold μF τF
    rw [if_pos (by omega)]; push_cast; rfl
  rw [sum_congr rfl e, ← sum_div, geom_sum_eq (by norm_num : (2 : ℚ) ≠ 1)]
  have hp : (2 : ℚ) ^ (m + 1 + 8) ≤ 2 ^ (g - 11) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hq : (0 : ℚ) < 2 ^ (g - 11) := by positivity
  rw [pow_add] at hp
  rw [div_le_iff₀ hq, show (2 : ℚ) - 1 = 1 by norm_num, div_one]
  generalize (2 : ℚ) ^ (m + 1) = P at *
  generalize (2 : ℚ) ^ (g - 11) = Q at *
  norm_num at hp ⊢
  linarith

theorem term2 (j g : ℕ) (hj : 11 ≤ j) (hjg : j < g) :
    (RF j g : ℚ) / (τF j : ℚ) = 2 ^ (g + 14) * (1 / 4) ^ j := by
  unfold RF τF
  obtain ⟨i, rfl⟩ : ∃ i, j = 11 + i := ⟨j - 11, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, g = 11 + i + e := ⟨g - (11 + i), by omega⟩
  rw [show 11 + i + e - (11 + i) + 3 = e + 3 by omega, show 11 + i - 11 = i by omega]
  push_cast
  have h4 : (2 : ℚ) ^ (2 * (11 + i)) * (1 / 4) ^ (11 + i) = 1 := by
    rw [pow_mul, ← mul_pow]; norm_num
  have h5 : (2 : ℚ) ^ (11 + i + e + 14) * 2 ^ i = 2 ^ (e + 3) * 2 ^ (2 * (11 + i)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [div_eq_iff (by positivity)]
  calc (2 : ℚ) ^ (e + 3) = 2 ^ (e + 3) * (2 ^ (2 * (11 + i)) * (1 / 4) ^ (11 + i)) := by rw [h4, mul_one]
    _ = (2 ^ (11 + i + e + 14) * 2 ^ i) * (1 / 4) ^ (11 + i) := by rw [h5]; ring
    _ = 2 ^ (11 + i + e + 14) * (1 / 4) ^ (11 + i) * 2 ^ i := by ring

theorem part2 (g : ℕ) (hg : 60 ≤ g) :
    ∑ j ∈ Ico (2 * g / 3 + 1) g, μF j g ≤ 1 / 48 := by
  set m := 2 * g / 3
  have e : ∀ j ∈ Ico (m + 1) g, μF j g = 2 ^ (g + 14) * (1 / 4 : ℚ) ^ j := by
    intro j hj
    have := mem_Ico.mp hj
    unfold μF
    rw [if_neg (by omega)]
    exact term2 j g (by omega) this.2
  rw [sum_congr rfl e, ← mul_sum]
  have h1 := geom_sum_Ico_le_of_lt_one (x := (1 / 4 : ℚ)) (m := m + 1) (n := g) (by norm_num) (by norm_num)
  have h2 : (2 : ℚ) ^ (g + 14) * (1 / 4) ^ (m + 1) ≤ 1 / 64 := by
    rw [show (1 / 4 : ℚ) = (1 / 2) ^ 2 by norm_num, ← pow_mul]
    have hle : g + 14 + 6 ≤ 2 * (m + 1) := by omega
    obtain ⟨d, hd⟩ : ∃ d, 2 * (m + 1) = g + 14 + 6 + d := ⟨2 * (m + 1) - (g + 20), by omega⟩
    rw [hd, pow_add (1 / 2 : ℚ) (g + 14 + 6) d]
    have k1 : (2 : ℚ) ^ (g + 14) * (1 / 2) ^ (g + 14 + 6) = 1 / 64 := by
      rw [pow_add (1 / 2 : ℚ) (g + 14) 6, ← mul_assoc, ← mul_pow]; norm_num
    have k2 : (1 / 2 : ℚ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc (2 : ℚ) ^ (g + 14) * ((1 / 2) ^ (g + 14 + 6) * (1 / 2) ^ d)
        = (2 ^ (g + 14) * (1 / 2) ^ (g + 14 + 6)) * (1 / 2) ^ d := by ring
      _ = 1 / 64 * (1 / 2) ^ d := by rw [k1]
      _ ≤ 1 / 64 := by linarith
  calc (2 : ℚ) ^ (g + 14) * ∑ j ∈ Ico (m + 1) g, (1 / 4 : ℚ) ^ j
      ≤ 2 ^ (g + 14) * ((1 / 4) ^ (m + 1) / (1 - 1 / 4)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 ^ (g + 14) * (1 / 4) ^ (m + 1)) * (4 / 3) := by ring
    _ ≤ (1 / 64) * (4 / 3) := by gcongr
    _ = 1 / 48 := by norm_num

/-! ## The structure -/

variable [Fam]

theorem numbersF (K0 : ℕ) (hK0 : 1 ≤ K0) : Numbers' K0 60 bF τF yF HF μF where
  pos j := by unfold τF; positivity
  low k hk x hx := by
    have hb := (mem_band.mp (Fam.sub k hx)).1
    rw [Lb_eq] at hb
    have h1 := Lg_half W0v g_pos k
    have hk0 : k ≠ 0 := by omega
    have h2 : 2 ^ grp k ≤ k := Nat.pow_log_le_self 2 hk0
    have h3 : yF (grp k) ≤ k / 2 := Nat.div_le_div_right h2
    have h4 : 2 ^ yF (grp k) ≤ 2 ^ (k / 2) := Nat.pow_le_pow_right (by norm_num) h3
    have h5 := g_pos
    nlinarith
  high k hk x hx := by
    have hb := (mem_band.mp (Fam.sub k hx)).2.1
    rw [Lb_eq] at hb
    have h1 := Lg_dbl W0v k
    have h2 := w0_le
    have h3 : k < 2 ^ (grp k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    have h4 : 2 ^ k * (W0v + 1) ≤ 2 ^ k * 2 ^ 320 := Nat.mul_le_mul_left _ h2
    have h5 : 2 ^ (k + 320) ≤ 2 ^ HF (grp k) := Nat.pow_le_pow_right (by norm_num) (by unfold HF; omega)
    rw [pow_add] at h5
    omega
  part j g hjg hg := by
    by_cases h : 3 * j ≤ 2 * g
    · right; unfold μF; rw [if_pos h]
    · left; exact ⟨RF j g, part_ineq j g hjg hg h, by unfold μF; rw [if_neg h]⟩
  sum g G hg := by
    have hm : 2 * g / 3 + 1 ≤ g := by omega
    rw [← sum_range_add_sum_Ico _ hm]
    have := part1 g hg
    have := part2 g hg
    have := tail_le g G (by omega)
    linarith
  tail G := (tail_le 60 G (by norm_num)).trans (by norm_num)

end A000041.NumbersF
#print axioms A000041.NumbersF.numbersF
