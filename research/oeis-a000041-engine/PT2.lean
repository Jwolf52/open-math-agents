import PTMod

namespace A000041.PT
open Finset

theorem a_add_le (n s : ℕ) : OMA.S_oeis_a000041.a (n + s) ≤ 2 ^ s * OMA.S_oeis_a000041.a n := by
  induction s with
  | zero => simp
  | succ s ih =>
    have := a_succ_le (n + s)
    rw [← add_assoc, pow_succ]
    nlinarith

theorem a_mono {i j : ℕ} (h : i ≤ j) (hi : 1 ≤ i) :
    OMA.S_oeis_a000041.a i ≤ OMA.S_oeis_a000041.a j := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (A000041.Rama.a_strictMono hi h).le

/-- As `certified`, but the digits are tested only at multiples of `g`. -/
theorem certified_sparse (b N J y g : ℕ) (hg : 0 < g) (hgb : g < b)
    (hJ : 2 * N ≤ (J + 1) * (3 * J + 2)) (hy : y < (2 ^ b) ^ N)
    (inv : y * qpos b J % (2 ^ b) ^ N = (y * qneg b J + 1) % (2 ^ b) ^ N)
    (top : ∀ c, c * g < N → y / (2 ^ b) ^ (c * g) % 2 ^ b < 2 ^ (b - g)) :
    ∀ n < N, OMA.S_oeis_a000041.a n = y / (2 ^ b) ^ n % 2 ^ b := by
  let x := 2 ^ b
  let S := ∑ i ∈ range N, OMA.S_oeis_a000041.a i * x ^ i
  have hx : 2 ^ g * 2 ^ (b - g) = 2 ^ b := by
    rw [← pow_add]; congr 1; omega
  have hmod : S % x ^ N = y := by
    rcases Nat.eq_zero_or_pos N with h0 | hN
    · subst h0
      simp only [pow_zero] at hy ⊢
      omega
    have h1 := packed b N hN
    have h2 := phi_eval b N J hJ
    have h3 : ((2 : ℤ) ^ b) ^ N ∣ (y : ℤ) * ((qpos b J : ℤ) - qneg b J) - 1 := by
      have := (Nat.modEq_iff_dvd (n := (2 ^ b) ^ N)).mp (show _ ≡ _ [MOD _] from inv)
      push_cast at this
      have e : (y : ℤ) * ((qpos b J : ℤ) - qneg b J) - 1 =
        -((y : ℤ) * qneg b J + 1 - y * qpos b J) := by ring
      rw [e, dvd_neg]; exact this
    have hS : (S : ℤ) = ∑ i ∈ range N, (OMA.S_oeis_a000041.a i : ℤ) * (2 ^ b) ^ i := by
      simp only [S, x]; push_cast; rfl
    rw [← hS] at h1
    have h4 : ((2 : ℤ) ^ b) ^ N ∣ (y : ℤ) - S := by
      generalize (∑ g ∈ range N, PowerSeries.coeff g (A000041.Rama.phi) * (2 ^ b) ^ g) = P at h1 h2
      generalize ((qpos b J : ℤ) - qneg b J) = Q at h2 h3
      have e : (y : ℤ) - S = S * (y * Q - 1) - y * (S * P - 1) + (S * y) * (P - Q) := by ring
      rw [e]
      exact dvd_add (dvd_sub (h3.mul_left _) (h1.mul_left _)) (h2.mul_left _)
    have h5 : S ≡ y [MOD x ^ N] := by
      rw [Nat.modEq_iff_dvd]; push_cast; exact h4
    exact (show S % x ^ N = y % x ^ N from h5).trans (Nat.mod_eq_of_lt hy)
  have same : ∀ n < N, S / x ^ n % x = y / x ^ n % x := by
    intro n hn
    rw [← hmod]
    have e : x ^ N = x ^ n * (x * x ^ (N - n - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [e, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  have bound : ∀ c, ∀ n, n ≤ c * g → n < N → OMA.S_oeis_a000041.a n < x := by
    intro c
    induction c with
    | zero =>
      intro n hn _
      have : n = 0 := by omega
      subst this
      have : OMA.S_oeis_a000041.a 0 = 1 := by decide +kernel
      rw [this]; exact Nat.one_lt_two_pow (by omega)
    | succ c ih =>
      intro n hn hN
      rcases Nat.lt_or_ge (c * g) n with h | h
      · have hc : c * g < N := by omega
        have d := digit OMA.S_oeis_a000041.a x (c * g) N hc fun i hi => ih i hi (by omega)
        have t := top c hc
        rw [same _ hc] at d
        change y / x ^ (c * g) % x < _ at t
        rw [d] at t
        have e := a_add_le (c * g) (n - c * g)
        rw [show c * g + (n - c * g) = n by omega] at e
        rw [Nat.succ_mul] at hn
        have p : 2 ^ (n - c * g) ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc OMA.S_oeis_a000041.a n ≤ 2 ^ (n - c * g) * OMA.S_oeis_a000041.a (c * g) := e
          _ ≤ 2 ^ g * OMA.S_oeis_a000041.a (c * g) := Nat.mul_le_mul_right _ p
          _ < 2 ^ g * 2 ^ (b - g) := Nat.mul_lt_mul_of_pos_left t (by positivity)
          _ = x := hx
      · exact ih n h hN
  intro n hn
  rw [← digit OMA.S_oeis_a000041.a x n N hn fun i hi => bound n i (by nlinarith) (by omega)]
  exact same n hn

/-- The pentagonal sums with shifts, which the kernel evaluates for large exponents. -/
def qposS (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => if j % 2 = 1 then qposS b j + (1 <<< (b * pm j) + 1 <<< (b * pp j)) else qposS b j
def qnegS (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if j % 2 = 1 then qnegS b j else qnegS b j + (1 <<< (b * pm j) + 1 <<< (b * pp j))

theorem qposS_eq (b j : ℕ) : qposS b j = qpos b j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [qposS, qpos, ih, Nat.one_shiftLeft]
theorem qnegS_eq (b j : ℕ) : qnegS b j = qneg b j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [qnegS, qneg, ih, Nat.one_shiftLeft]

end A000041.PT
#print axioms A000041.PT.certified_sparse
