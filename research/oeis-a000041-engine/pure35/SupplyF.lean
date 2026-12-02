import RatioPub
import E48Mod

/-! Supply (frozen design, first coin p(8208)+2): every golden block from block 1 on contains many weights at indices 35m+19.
The growth step `log_ratio_le` is from the merged proof of R1.H2.R1.H2 (PR 45041), made public here. -/
namespace A000041.SupplyF
open Finset Real
open A000041.E48 (Lb Lg Lg_ge Lg_lt band mem_band g_pos Lb_pos)
open A000041.F0 (W0v w0_eq)
open A000041.E39 (u u_def)

local notation "pa" => OMA.S_oeis_a000041.a

theorem a_pos (n : ℕ) : 0 < pa n := OMA.P_A000041_Growth.a_pos n

theorem step (n : ℕ) (hn : 8100 ≤ n) : (pa (n + 1) : ℝ) ≤ pa n * exp ((138 / 100) / sqrt n) := by
  have h := OMA.P_A000041_Growth.log_ratio_le hn
  have h1 : (0 : ℝ) < pa n := by exact_mod_cast a_pos n
  have h2 : (0 : ℝ) < pa (n + 1) := by exact_mod_cast a_pos (n + 1)
  rw [log_le_iff_le_exp (div_pos h2 h1), div_le_iff₀ h1] at h
  linarith

theorem iter (n : ℕ) (hn : 8100 ≤ n) (d : ℕ) :
    (pa (n + d) : ℝ) ≤ pa n * exp ((138 / 100) * d / sqrt n) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs := step (n + d) (by omega)
    have hq : sqrt (n : ℝ) ≤ sqrt ((n + d : ℕ) : ℝ) := sqrt_le_sqrt (by push_cast; linarith)
    have hp : 0 < sqrt (n : ℝ) := sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have h3 : (138 / 100) / sqrt ((n + d : ℕ) : ℝ) ≤ (138 / 100) / sqrt n :=
      div_le_div_of_nonneg_left (by norm_num) hp hq
    have h4 : exp ((138 / 100) / sqrt ((n + d : ℕ) : ℝ)) ≤ exp ((138 / 100) / sqrt n) := exp_le_exp.mpr h3
    have h0 : (0 : ℝ) ≤ pa (n + d) := Nat.cast_nonneg _
    calc (pa (n + (d + 1)) : ℝ) = pa (n + d + 1) := by rw [add_assoc]
      _ ≤ pa (n + d) * exp ((138 / 100) / sqrt ((n + d : ℕ) : ℝ)) := hs
      _ ≤ pa (n + d) * exp ((138 / 100) / sqrt n) := mul_le_mul_of_nonneg_left h4 h0
      _ ≤ pa n * exp ((138 / 100) * d / sqrt n) * exp ((138 / 100) / sqrt n) :=
          mul_le_mul_of_nonneg_right ih (exp_pos _).le
      _ = pa n * exp ((138 / 100) * (d + 1 : ℕ) / sqrt n) := by
          rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring

/-- The same for weights `a + 2`. -/
theorem iter2 (n : ℕ) (hn : 8100 ≤ n) (d : ℕ) :
    ((pa (n + d) + 2 : ℕ) : ℝ) ≤ (pa n + 2 : ℕ) * exp ((138 / 100) * d / sqrt n) := by
  have h := iter n hn d
  have he : 1 ≤ exp ((138 / 100) * d / sqrt n) := one_le_exp (by positivity)
  push_cast
  nlinarith

theorem exp_small {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : exp x ≤ 1 + x + x ^ 2 := by
  have := abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  have := le_abs_self (exp x - 1 - x)
  linarith

theorem exp_four_tenths : exp (4 / 10) ≤ 3 / 2 := by
  have h : exp (4 / 10) ^ 5 = exp 1 ^ 2 := by rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
  have he := exp_one_lt_d9
  have hp := exp_pos (4 / 10 : ℝ)
  by_contra hc
  push Not at hc
  have : (3 / 2 : ℝ) ^ 5 < exp (4 / 10) ^ 5 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  rw [h] at this
  have : exp 1 ^ 2 < (2.7182818286 : ℝ) ^ 2 := pow_lt_pow_left₀ he (exp_pos 1).le (by norm_num)
  norm_num at *
  linarith

/-- Upper bound of the weights by the square root of the index. -/
theorem upper (n : ℕ) (hn : 8100 ≤ n) :
    ((pa n + 2 : ℕ) : ℝ) ≤ (pa 8100 + 2 : ℕ) * exp ((28 / 10) * (sqrt n - 90)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : sqrt (8100 : ℕ) = (90 : ℝ) := by
      rw [show ((8100 : ℕ) : ℝ) = 90 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [this, sub_self, mul_zero, exp_zero, mul_one]
  | succ n hn ih =>
    have h1 := iter2 n hn 1
    have hp : 0 < sqrt (n : ℝ) := sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have hq : sqrt (n : ℝ) < sqrt ((n + 1 : ℕ) : ℝ) := sqrt_lt_sqrt (by positivity) (by push_cast; linarith)
    -- 1.38 / sqrt n <= 2.8 (sqrt (n+1) - sqrt n)
    have key : (138 / 100) / sqrt n ≤ (28 / 10) * (sqrt ((n + 1 : ℕ) : ℝ) - sqrt n) := by
      have hsq : sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = n + 1 := by rw [sq_sqrt (by positivity)]; push_cast; ring
      have hsq' : sqrt (n : ℝ) ^ 2 = n := sq_sqrt (by positivity)
      have big : (90 : ℝ) ≤ sqrt n := by
        rw [show (90 : ℝ) = sqrt (90 ^ 2) by rw [sqrt_sq (by norm_num)]]
        exact sqrt_le_sqrt (by push_cast; norm_num; exact_mod_cast hn)
      rw [div_le_iff₀ hp]
      set A := sqrt ((n + 1 : ℕ) : ℝ)
      set B := sqrt (n : ℝ)
      have hAB : (A - B) * (A + B) = 1 := by nlinarith
      nlinarith
    calc ((pa (n + 1) + 2 : ℕ) : ℝ) ≤ (pa n + 2 : ℕ) * exp ((138 / 100) * (1 : ℕ) / sqrt n) := h1
      _ ≤ (pa 8100 + 2 : ℕ) * exp ((28 / 10) * (sqrt n - 90)) * exp ((138 / 100) * (1 : ℕ) / sqrt n) :=
          mul_le_mul_of_nonneg_right ih (exp_pos _).le
      _ ≤ (pa 8100 + 2 : ℕ) * exp ((28 / 10) * (sqrt ((n + 1 : ℕ) : ℝ) - 90)) := by
          rw [mul_assoc, ← exp_add]
          refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
          push_cast at key ⊢
          linarith

theorem Lg_zero (g : ℕ) : Lg g 0 = g := rfl
theorem Lg_one' (g : ℕ) : Lg g 1 = g + 1 := rfl
theorem Lg_add2 (g k : ℕ) : Lg g (k + 2) = Lg g (k + 1) + Lg g k := rfl

theorem Lg_le_two (g : ℕ) (k : ℕ) (hk : 1 ≤ k) : Lg g (k + 1) ≤ 2 * Lg g k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Lg_add2]
  have h := Lg_ge g j
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    have : Lg 0 j ≤ Lg 0 (j + 1) := by
      induction j with
      | zero => rw [Lg_zero, Lg_one']; omega
      | succ j ih => rw [Lg_add2]; omega
    omega
  · have := (Lg_lt g hg j).le; omega

/-- Blocks grow by at least 3/2 from block 1 on. -/
theorem Lg_ratio (g : ℕ) (hg : 0 < g) (k : ℕ) (hk : 1 ≤ k) : 3 * Lg g k ≤ 2 * Lg g (k + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show j + 1 + 1 = j + 2 by rfl, Lg_add2]
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    show 3 * Lg g 1 ≤ 2 * (Lg g 1 + Lg g 0)
    rw [Lg_one', Lg_zero]; omega
  · have := Lg_le_two g j h; omega

theorem Lg_pow (g : ℕ) (hg : 0 < g) (k : ℕ) (hk : 1 ≤ k) : (g : ℝ) * (3 / 2) ^ (k - 1) ≤ Lg g k := by
  induction k, hk using Nat.le_induction with
  | base => rw [Lg_one']; push_cast; simp
  | succ k hk ih =>
    have := Lg_ratio g hg k hk
    have h : (3 : ℝ) * Lg g k ≤ 2 * Lg g (k + 1) := by exact_mod_cast this
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
    nlinarith

/-- One step from the index before the block. -/
theorem first_in (L n : ℕ) (hn0 : 8101 ≤ n) (hprev : pa (n - 1) + 2 < L) :
    ((pa n + 2 : ℕ) : ℝ) ≤ (1016 / 1000) * L := by
  have hstep := iter2 (n - 1) (by omega) 1
  rw [show n - 1 + 1 = n by omega] at hstep
  set q := sqrt ((n - 1 : ℕ) : ℝ) with hq
  have hsn1 : (90 : ℝ) ≤ q := by
    rw [hq, show (90 : ℝ) = sqrt (90 ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by norm_num; exact_mod_cast (by omega : 8100 ≤ n - 1))
  set x := (138 / 100) * ((1 : ℕ) : ℝ) / q with hx
  have hx1 : x ≤ 138 / 9000 := by
    rw [hx, div_le_div_iff₀ (by linarith) (by norm_num)]; push_cast; nlinarith
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have he := exp_small hx0 (by linarith)
  have he1 : exp x ≤ 1016 / 1000 := by nlinarith
  have hp : ((pa (n - 1) + 2 : ℕ) : ℝ) ≤ L := by exact_mod_cast hprev.le
  have h0 : (0 : ℝ) ≤ ((pa (n - 1) + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((pa n + 2 : ℕ) : ℝ) ≤ ((pa (n - 1) + 2 : ℕ) : ℝ) * exp x := hstep
    _ ≤ L * (1016 / 1000) := mul_le_mul hp he1 (exp_pos _).le (by positivity)
    _ = (1016 / 1000) * L := by ring

/-- A run of `floor (sqrt n / 5)` indices stays below 1.38 times the first weight. -/
theorem run (n d : ℕ) (hn : 8100 ≤ n) (hd : (d : ℝ) ≤ sqrt n / 5) :
    ((pa (n + d) + 2 : ℕ) : ℝ) ≤ ((pa n + 2 : ℕ) : ℝ) * (1353 / 1000) := by
  have h1 := iter2 n hn d
  set q := sqrt (n : ℝ) with hq
  have hsn : (90 : ℝ) ≤ q := by
    rw [hq, show (90 : ℝ) = sqrt (90 ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by norm_num; exact_mod_cast hn)
  set x := (138 / 100) * (d : ℝ) / q with hx
  have hx1 : x ≤ 276 / 1000 := by
    rw [hx, div_le_iff₀ (by linarith)]; nlinarith
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have he := exp_small hx0 (by linarith)
  have he2 : exp x ≤ 1353 / 1000 := by nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_left he2 (Nat.cast_nonneg _))

/-- Lower bound of the index from the size of the weight. -/
theorem sqrt_bound (G n k : ℕ) (hk : 1 ≤ k) (hn : 8100 ≤ n) (hG : pa 8100 + 2 ≤ G) (hG0 : 0 < G)
    (hlow : (G : ℝ) * (3 / 2) ^ (k - 1) ≤ ((pa n + 2 : ℕ) : ℝ)) : ((k : ℝ) - 1) / 7 ≤ sqrt n := by
  have hup := upper n hn
  have hg8 : ((pa 8100 + 2 : ℕ) : ℝ) ≤ G := by exact_mod_cast hG
  have hpow : exp ((4 / 10) * (k - 1 : ℕ)) ≤ (3 / 2) ^ (k - 1) := by
    rw [mul_comm, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le exp_four_tenths _
  have hgp : (0 : ℝ) < G := by exact_mod_cast hG0
  have c1 : (G : ℝ) * exp ((4 / 10) * (k - 1 : ℕ)) ≤ (G : ℝ) * exp ((28 / 10) * (sqrt n - 90)) :=
    calc (G : ℝ) * exp ((4 / 10) * (k - 1 : ℕ)) ≤ (G : ℝ) * (3 / 2) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left hpow hgp.le
      _ ≤ ((pa n + 2 : ℕ) : ℝ) := hlow
      _ ≤ ((pa 8100 + 2 : ℕ) : ℝ) * exp ((28 / 10) * (sqrt n - 90)) := hup
      _ ≤ (G : ℝ) * exp ((28 / 10) * (sqrt n - 90)) := mul_le_mul_of_nonneg_right hg8 (exp_pos _).le
  have c2 := exp_le_exp.mp (le_of_mul_le_mul_left c1 hgp)
  have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
  rw [this] at c2
  have : (0 : ℝ) ≤ sqrt n := sqrt_nonneg _
  linarith

theorem count_bound (n D : ℕ) (hD1 : sqrt (n : ℝ) / 5 - 1 ≤ (D : ℝ)) (hsq : ((0 : ℝ)) ≤ sqrt n) (k : ℕ)
    (hk : ((k : ℝ) - 1) / 7 ≤ sqrt n) : ((k : ℝ) - 1) / 1225 - 3 ≤ (((D - 54) / 35 : ℕ) : ℝ) := by
  have h35 : (D - 54) / 35 * 35 + 35 > D - 54 := by omega
  have hc : ((D - 54 : ℕ) : ℝ) ≥ (D : ℝ) - 54 := by
    rcases le_or_gt 54 D with h | h
    · rw [Nat.cast_sub h]; norm_num
    · rw [Nat.sub_eq_zero_of_le h.le]; push_cast
      have : (D : ℝ) < 54 := by exact_mod_cast h
      linarith
  have : (((D - 54) / 35 : ℕ) : ℝ) * 35 + 35 > ((D - 54 : ℕ) : ℝ) := by exact_mod_cast h35
  linarith

theorem u_big : pa 8100 + 2 < W0v := by
  have t : pa 8100 < pa 8208 := A000041.Rama.a_strictMono (by norm_num) (by norm_num)
  rw [← w0_eq]; exact Nat.add_lt_add_right t 2

/-- The late coins of a block: divisible by neither 5 nor 7. -/
noncomputable def late (k : ℕ) : Finset ℕ := (band k).filter fun v => ¬ 5 ∣ v ∧ ¬ 7 ∣ v

theorem late_sub (k : ℕ) : late k ⊆ band k := filter_subset _ _

theorem ndvd57 {v : ℕ} (h : v.Coprime 35) : ¬ 5 ∣ v ∧ ¬ 7 ∣ v := by
  constructor
  · intro d
    have : 5 ∣ Nat.gcd v 35 := Nat.dvd_gcd d (by norm_num)
    rw [h] at this; norm_num at this
  · intro d
    have : 7 ∣ Nat.gcd v 35 := Nat.dvd_gcd d (by norm_num)
    rw [h] at this; norm_num at this

/-- Supply: block `k` contains at least `(k - 1)/1225 - 3` weights at indices `35m + 19`. -/
theorem supply (k : ℕ) (hk : 1 ≤ k) : ((k : ℝ) - 1) / 1225 - 3 ≤ (late k).card := by
  classical
  have hgk : W0v ≤ Lb k := Lb_pos k
  have hG8 : pa 8100 + 2 < W0v := u_big
  generalize hG : W0v = G at hgk hG8
  have hex : ∃ n, 8101 ≤ n ∧ Lb k ≤ pa n + 2 := by
    obtain ⟨n, hn⟩ : ∃ n, Lb k + 8101 < n := ⟨Lb k + 8102, by omega⟩
    refine ⟨n + 1, by omega, ?_⟩
    have : n < pa (n + 1) := by
      clear hn
      induction n with
      | zero => exact a_pos 1
      | succ n ih =>
        have := A000041.Rama.a_strictMono (i := n + 1) (j := n + 1 + 1) (by omega) (by omega)
        omega
    omega
  let n := Nat.find hex
  have hn0 : 8101 ≤ n := (Nat.find_spec hex).1
  have hn : Lb k ≤ pa n + 2 := (Nat.find_spec hex).2
  have hprev : pa (n - 1) + 2 < Lb k := by
    have := Nat.find_min hex (show n - 1 < n by omega)
    rcases Nat.eq_or_lt_of_le hn0 with h | h
    · rw [show n - 1 = 8100 by omega]; omega
    · simp only [not_and, not_le] at this; exact this (by omega)
  have hwn := first_in (Lb k) n hn0 hprev
  let D := Nat.floor (sqrt (n : ℝ) / 5)
  have hD : (D : ℝ) ≤ sqrt n / 5 := Nat.floor_le (by positivity)
  have hrat : 3 * Lb k ≤ 2 * Lb (k + 1) := Lg_ratio _ g_pos k hk
  have inblock : ∀ d ≤ D, Lb k ≤ pa (n + d) + 2 ∧ pa (n + d) + 2 < Lb (k + 1) := by
    intro d hd
    constructor
    · rcases Nat.eq_zero_or_pos d with h | h
      · rw [h, add_zero]; exact hn
      · have := A000041.Rama.a_strictMono (i := n) (j := n + d) (by omega) (by omega); omega
    · have h1 := run n d (by omega) (le_trans (by exact_mod_cast hd) hD)
      have hr : (3 : ℝ) * Lb k ≤ 2 * Lb (k + 1) := by exact_mod_cast hrat
      have hlb : (0 : ℝ) < Lb k := by
        have : 0 < Lb k := lt_of_lt_of_le g_pos (Lb_pos _)
        exact_mod_cast this
      have : ((pa (n + d) + 2 : ℕ) : ℝ) < Lb (k + 1) := by
        have e1 : ((pa (n + d) + 2 : ℕ) : ℝ) ≤ (1016 / 1000) * Lb k * (1353 / 1000) :=
          h1.trans (mul_le_mul_of_nonneg_right hwn (by norm_num))
        linarith
      exact_mod_cast this
  let m0 := n / 35 + 1
  let J := (D - 54) / 35
  have img : (range J).image (fun j => pa (35 * (m0 + j) + 19) + 2) ⊆ late k := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    have hj' := mem_range.mp hj
    have lo : n ≤ 35 * (m0 + j) + 19 := by omega
    have hi : 35 * (m0 + j) + 19 - n ≤ D := by
      have : 35 * j ≤ D - 54 := by omega
      omega
    obtain ⟨h1, h2⟩ := inblock (35 * (m0 + j) + 19 - n) hi
    rw [show n + (35 * (m0 + j) + 19 - n) = 35 * (m0 + j) + 19 by omega] at h1 h2
    refine mem_filter.mpr ⟨?_, ndvd57 (A000041.Rama.coprime_35 _)⟩
    refine mem_band.mpr ⟨h1, h2, ⟨35 * (m0 + j) + 19, by omega, rfl⟩,
      fun x hx d => by
        have one : Nat.gcd x 35 = 1 := Nat.Coprime.of_dvd_left d (A000041.Rama.coprime_35 _)
        have := A000041.CoreP.Z_gcd x hx
        omega, ?_⟩
    rw [hG]; exact le_trans hgk h1
  have inj : Set.InjOn (fun j => pa (35 * (m0 + j) + 19) + 2) ((range J : Finset ℕ) : Set ℕ) := by
    intro i _ j _ e
    simp only at e
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | lt
    · have := A000041.Rama.a_strictMono (i := 35 * (m0 + i) + 19) (j := 35 * (m0 + j) + 19) (by omega) (by omega); omega
    · have := A000041.Rama.a_strictMono (i := 35 * (m0 + j) + 19) (j := 35 * (m0 + i) + 19) (by omega) (by omega); omega
  have hcard : J ≤ (late k).card := by
    have := card_le_card img
    rwa [card_image_of_injOn inj, card_range] at this
  have hlow : (G : ℝ) * (3 / 2) ^ (k - 1) ≤ ((pa n + 2 : ℕ) : ℝ) := by
    have := Lg_pow G (by omega) k hk
    have e : Lb k = Lg G k := by rw [← hG]; rfl
    have hn' : ((Lb k : ℕ) : ℝ) ≤ ((pa n + 2 : ℕ) : ℝ) := by exact_mod_cast hn
    rw [e] at hn'
    linarith
  have hG0 : 0 < G := by omega
  have hsq := sqrt_bound G n k hk (by omega) hG8.le hG0 hlow
  have hD1 : sqrt (n : ℝ) / 5 - 1 ≤ (D : ℝ) := by
    have := Nat.lt_floor_add_one (sqrt (n : ℝ) / 5); simp only [D]; linarith
  have hJ := count_bound n D hD1 (sqrt_nonneg _) k hsq
  calc ((k : ℝ) - 1) / 1225 - 3 ≤ J := hJ
    _ ≤ (late k).card := by exact_mod_cast hcard

end A000041.SupplyF
#print axioms A000041.SupplyF.supply
