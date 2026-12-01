import OMAReductions.R_oeis_a000041_R1
import Mathlib.RingTheory.PowerSeries.Derivative

noncomputable section

namespace OMA.Jacobi

open PowerSeries

/-- `tr j = j (j - 1) / 2`, without division. -/
def tr : ℕ → ℕ
  | 0 => 0
  | j + 1 => tr j + j

theorem tr_add (a b : ℕ) : tr (a + b) = tr a + tr b + a * b := by
  induction b with
  | zero => simp [tr]
  | succ b ih => rw [← add_assoc, tr, ih, tr]; ring

theorem two_tr (x : ℕ) : 2 * tr (x + 1) = (x + 1) * x := by
  induction x with
  | zero => simp [tr]
  | succ x ih => rw [tr, mul_add, ih]; ring

theorem le_tr (m : ℕ) : m ≤ tr (m + 1) := by
  have := two_tr m
  nlinarith

/-- `q`-Pochhammer `(q; q)_n = ∏_{i < n} (1 - q^{i+1})`. -/
def E (n : ℕ) : ℤ⟦X⟧ := ∏ i ∈ Finset.range n, (1 - X ^ (i + 1))

theorem E_succ (n : ℕ) : E (n + 1) = E n * (1 - X ^ (n + 1)) := by
  rw [E, Finset.prod_range_succ]; rfl

theorem E_zero : E 0 = 1 := by simp [E]

theorem constantCoeff_E (n : ℕ) : constantCoeff (E n) = 1 := by
  induction n with
  | zero => simp [E_zero]
  | succ n ih => rw [E_succ, map_mul, ih]; simp

theorem isUnit_E (n : ℕ) : IsUnit (E n) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_E]; exact isUnit_one

theorem E_ne_zero (n : ℕ) : E n ≠ 0 := (isUnit_E n).ne_zero

/-- `X^{r+1} ∣ E a - E r` for `a ≥ r`. -/
theorem E_stable (r : ℕ) : ∀ a, r ≤ a → (X : ℤ⟦X⟧) ^ (r + 1) ∣ E a - E r := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    have : E (a + 1) - E r = (E a - E r) - E a * X ^ (a + 1) := by rw [E_succ]; ring
    rw [this]
    exact dvd_sub ih (Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _)

/-- Gaussian binomial coefficients by the Pascal rule `[N+1, k+1] = [N, k+1] + q^{N-k} [N, k]`. -/
def G : ℕ → ℕ → ℤ⟦X⟧
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | N + 1, k + 1 => G N (k + 1) + X ^ (N - k) * G N k

theorem G_zero_right (N : ℕ) : G N 0 = 1 := by cases N <;> rfl

theorem G_succ_succ (N k : ℕ) : G (N + 1) (k + 1) = G N (k + 1) + X ^ (N - k) * G N k := rfl

theorem G_eq_zero : ∀ N k, N < k → G N k = 0
  | 0, k + 1, _ => rfl
  | N + 1, k + 1, h => by
    rw [G_succ_succ, G_eq_zero N (k + 1) (by omega), G_eq_zero N k (by omega)]; simp

theorem G_self : ∀ N, G N N = 1
  | 0 => rfl
  | N + 1 => by rw [G_succ_succ, G_eq_zero N (N + 1) (by omega), G_self N]; simp

/-- `[N, k] (q;q)_k (q;q)_{N-k} = (q;q)_N`. -/
theorem G_prod : ∀ N k, k ≤ N → G N k * E k * E (N - k) = E N
  | N, 0, _ => by rw [G_zero_right, E_zero, Nat.sub_zero]; ring
  | 0, k + 1, h => by omega
  | N + 1, k + 1, h => by
    rw [G_succ_succ, show N + 1 - (k + 1) = N - k by omega]
    rcases Nat.lt_or_ge k N with hk | hk
    · have h1 := G_prod N (k + 1) (by omega)
      have h2 := G_prod N k (by omega)
      have e1 : E (N - k) = E (N - (k + 1)) * (1 - X ^ (N - k)) := by
        have := E_succ (N - (k + 1))
        rwa [show N - (k + 1) + 1 = N - k by omega] at this
      rw [E_succ N]
      calc (G N (k + 1) + X ^ (N - k) * G N k) * E (k + 1) * E (N - k)
          = (G N (k + 1) * E (k + 1) * E (N - (k + 1))) * (1 - X ^ (N - k)) +
            X ^ (N - k) * (G N k * E k * E (N - k)) * (1 - X ^ (k + 1)) := by
            rw [e1, E_succ k]; ring
        _ = E N * (1 - X ^ (N + 1)) := by
            rw [G_prod N (k + 1) (by omega), h2]
            have : (X : ℤ⟦X⟧) ^ (N - k) * X ^ (k + 1) = X ^ (N + 1) := by
              rw [← pow_add]; congr 1; omega
            linear_combination (-1 : ℤ⟦X⟧) * this * E N
    · have hkN : k = N := by omega
      subst hkN
      rw [G_eq_zero k (k + 1) (by omega), G_self, Nat.sub_self, E_zero]; simp

theorem G_symm (N k : ℕ) (hk : k ≤ N) : G N k = G N (N - k) := by
  have h1 := G_prod N k hk
  have h2 := G_prod N (N - k) (by omega)
  rw [show N - (N - k) = k by omega] at h2
  have hne : E k * E (N - k) ≠ 0 := mul_ne_zero (E_ne_zero _) (E_ne_zero _)
  apply mul_right_cancel₀ hne
  rw [← mul_assoc, h1, ← mul_assoc, mul_assoc (G N (N - k)), mul_comm (E k), ← mul_assoc, h2]

/-- `[N, k] · (q;q)_r ≡ 1 (mod q^{r+1})` for `r = N - k`, `r ≤ k`. -/
theorem G_mul_E_cong (N k : ℕ) (hk : k ≤ N) (hr : N - k ≤ k) :
    (X : ℤ⟦X⟧) ^ (N - k + 1) ∣ G N k * E (N - k) - 1 := by
  set r := N - k
  have hp := G_prod N k hk
  have h3 : (X : ℤ⟦X⟧) ^ (r + 1) ∣ E r * (G N k * E r - 1) := by
    have : E r * (G N k * E r - 1) =
        G N k * E r * (E r - E k) + (E N - E r) := by rw [← hp]; ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_left (by
      rw [← neg_sub]; exact (E_stable r k hr).neg_right) _) (E_stable r N (by omega))
  exact ((isUnit_E r).dvd_mul_left).1 h3

/-! ## The Gaussian binomial theorem in `ℤ⟦X⟧[(Polynomial.X : Polynomial ℤ⟦X⟧)]` -/


/-- `∏_{i < N} (1 - q^i (Polynomial.X : Polynomial ℤ⟦X⟧))`. -/
def P (N : ℕ) : Polynomial ℤ⟦X⟧ := ∏ i ∈ Finset.range N, (1 - Polynomial.C (X ^ i) * (Polynomial.X : Polynomial ℤ⟦X⟧))

/-- Its coefficients `(-1)^j q^{j(j-1)/2} [N, j]`. -/
def c (N j : ℕ) : ℤ⟦X⟧ := (-1) ^ j * X ^ tr j * G N j

theorem coeff_P : ∀ N j, (P N).coeff j = c N j := by
  intro N
  induction N with
  | zero =>
    intro j
    rcases j with _ | j
    · simp [P, c, tr, G]
    · simp [P, c, G, Polynomial.coeff_one]
  | succ N ih =>
    intro j
    have hP : P (N + 1) = P N - Polynomial.C (X ^ N) * (P N * (Polynomial.X : Polynomial ℤ⟦X⟧)) := by
      rw [P, Finset.prod_range_succ, ← P]; ring
    rw [hP, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases j with _ | j
    · rw [Polynomial.coeff_mul_X_zero, ih]; simp [c, tr, G_zero_right]
    · rw [Polynomial.coeff_mul_X, ih, ih]
      simp only [c, G_succ_succ, tr]
      rcases Nat.lt_or_ge N j with hj | hj
      · rw [G_eq_zero N j hj, G_eq_zero N (j + 1) (by omega)]; ring
      · have : (X : ℤ⟦X⟧) ^ (tr j + j) * X ^ (N - j) = X ^ N * X ^ tr j := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        linear_combination (-1 : ℤ⟦X⟧) ^ j * G N j * this

theorem P_sum (N : ℕ) : P N = ∑ j ∈ Finset.range (N + 1), Polynomial.C (c N j) * (Polynomial.X : Polynomial ℤ⟦X⟧) ^ j := by
  ext k
  rw [coeff_P, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [c, G_eq_zero N k (by simp at h; omega)]; simp

/-! ## The two-sided product and the substitution `(Polynomial.X : Polynomial ℤ⟦X⟧) ↦ q^n (Polynomial.X : Polynomial ℤ⟦X⟧)` -/

/-- `(1 - (Polynomial.X : Polynomial ℤ⟦X⟧)) ∏_{i=1}^{n} (q^i - (Polynomial.X : Polynomial ℤ⟦X⟧))(1 - q^i (Polynomial.X : Polynomial ℤ⟦X⟧))`. -/
def F (n : ℕ) : Polynomial ℤ⟦X⟧ :=
  ∏ i ∈ Finset.range n, ((Polynomial.C (X ^ (i + 1)) - (Polynomial.X : Polynomial ℤ⟦X⟧)) * (1 - Polynomial.C (X ^ (i + 1)) * (Polynomial.X : Polynomial ℤ⟦X⟧)))

def H (n : ℕ) : Polynomial ℤ⟦X⟧ := (1 - (Polynomial.X : Polynomial ℤ⟦X⟧)) * F n

theorem coeff_comp_C_mul_X (p : Polynomial ℤ⟦X⟧) (a : ℤ⟦X⟧) (k : ℕ) :
    (p.comp (Polynomial.C a * (Polynomial.X : Polynomial ℤ⟦X⟧))).coeff k = a ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq,
      mul_add]
  | monomial n b =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    split_ifs with h1 h2 h2
    · subst h1; ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp

theorem sum_succ_eq_tr (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) = tr (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih]; rfl

theorem H_comp (n : ℕ) : (H n).comp (Polynomial.C (X ^ n) * (Polynomial.X : Polynomial ℤ⟦X⟧)) = Polynomial.C (X ^ tr (n + 1)) * P (2 * n + 1) := by
  have hfac : ∀ i ∈ Finset.range n,
      (((Polynomial.C (X ^ (i + 1)) - (Polynomial.X : Polynomial ℤ⟦X⟧)) * (1 - Polynomial.C (X ^ (i + 1)) * (Polynomial.X : Polynomial ℤ⟦X⟧))).comp (Polynomial.C (X ^ n) * (Polynomial.X : Polynomial ℤ⟦X⟧))) =
      Polynomial.C (X ^ (i + 1)) * ((1 - Polynomial.C (X ^ (n - 1 - i)) * (Polynomial.X : Polynomial ℤ⟦X⟧)) * (1 - Polynomial.C (X ^ (n + (i + 1))) * (Polynomial.X : Polynomial ℤ⟦X⟧))) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.one_comp]
    have e1 : (X : ℤ⟦X⟧) ^ (i + 1) * X ^ (n - 1 - i) = X ^ n := by
      rw [← pow_add]; congr 1; omega
    have e2 : (X : ℤ⟦X⟧) ^ (i + 1) * X ^ n = X ^ (n + (i + 1)) := by
      rw [← pow_add]; congr 1; omega
    have e1' : Polynomial.C ((X : ℤ⟦X⟧) ^ n) =
         Polynomial.C (X ^ (i + 1)) * Polynomial.C (X ^ (n - 1 - i)) := by rw [← map_mul, e1]
    have e2' : Polynomial.C ((X : ℤ⟦X⟧) ^ (n + (i + 1))) =
         Polynomial.C (X ^ (i + 1)) * Polynomial.C (X ^ n) := by rw [← map_mul, e2]
    linear_combination (-((Polynomial.X : Polynomial ℤ⟦X⟧) * (1 - Polynomial.C (X ^ (i + 1)) * Polynomial.C (X ^ n) * (Polynomial.X : Polynomial ℤ⟦X⟧)))) * e1' +
      (Polynomial.C (X ^ (i + 1)) * (1 - Polynomial.C (X ^ (n - 1 - i)) * (Polynomial.X : Polynomial ℤ⟦X⟧)) * (Polynomial.X : Polynomial ℤ⟦X⟧)) * e2'
  rw [H, F, Polynomial.mul_comp, Polynomial.prod_comp, Finset.prod_congr rfl hfac,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
    sum_succ_eq_tr, P, show 2 * n + 1 = n + (n + 1) by ring, Finset.prod_range_add,
    Finset.prod_range_succ', ← Finset.prod_range_reflect (fun i => 1 - Polynomial.C (X ^ i) * (Polynomial.X : Polynomial ℤ⟦X⟧)) n]
  simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp, add_zero]
  ring

/-- The exponent `e_j = T_m` with `m = j - n - 1` (and `T_{-m-1} = T_m`). -/
def e (n j : ℕ) : ℕ := if n + 1 ≤ j then tr (j - n) else tr (n + 1 - j)

theorem two_tr' (j : ℕ) : 2 * tr j + j = j * j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [tr]; nlinarith

theorem e_spec (n j : ℕ) : e n j + n * j = tr (n + 1) + tr j := by
  unfold e
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, j = n + 1 + m := ⟨j - (n + 1), by omega⟩
    rw [show n + 1 + m - n = m + 1 by omega, tr_add (n + 1) m]
    have h1 := two_tr' (n + 1)
    have h2 : tr (m + 1) = tr m + m := rfl
    nlinarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = j + k := ⟨n - j, by omega⟩
    rw [show j + k + 1 - j = k + 1 by omega, show j + k + 1 = j + (k + 1) by ring,
      tr_add j (k + 1)]
    have h1 := two_tr' j
    nlinarith

/-- The coefficients of `H n`. -/
def h (n j : ℕ) : ℤ⟦X⟧ := (-1) ^ j * X ^ e n j * G (2 * n + 1) j

theorem H_sum (n : ℕ) : H n = ∑ j ∈ Finset.range (2 * n + 2), Polynomial.C (h n j) * (Polynomial.X : Polynomial ℤ⟦X⟧) ^ j := by
  refine Polynomial.ext (fun k => ?_)
  have hc := congrArg (fun p => Polynomial.coeff p k) (H_comp n)
  rw [coeff_comp_C_mul_X, Polynomial.coeff_C_mul, coeff_P] at hc
  have hne : ((X : ℤ⟦X⟧) ^ n) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ X_ne_zero)
  apply mul_left_cancel₀ hne
  rw [hc, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rw [h, c, ← pow_mul]
    have := e_spec n k
    have : (X : ℤ⟦X⟧) ^ (n * k) * X ^ e n k = X ^ tr (n + 1) * X ^ tr k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    linear_combination (-1 : ℤ⟦X⟧) * (-1 : ℤ⟦X⟧) ^ k * G (2 * n + 1) k * this
  · rw [c, G_eq_zero _ k (by simp at hk; omega)]; simp

/-! ## The derivative at `(Polynomial.X : Polynomial ℤ⟦X⟧) = 1` -/

theorem F_eval_one (n : ℕ) : (F n).eval 1 = (-1) ^ n * E n ^ 2 := by
  rw [F, Polynomial.eval_prod, E, ← Finset.prod_pow,
    show ((-1 : ℤ⟦X⟧)) ^ n = ∏ _i ∈ Finset.range n, (-1 : ℤ⟦X⟧) by simp, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  ring

theorem raw (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n + 2), h n j * (j : ℤ⟦X⟧) = -((-1) ^ n * E n ^ 2) := by
  have h1 : (Polynomial.derivative (H n)).eval 1 = -(F n).eval 1 := by
    rw [H, Polynomial.derivative_mul]
    simp [Polynomial.eval_add, Polynomial.eval_mul]
  have h2 : (Polynomial.derivative (H n)).eval 1 =
      ∑ j ∈ Finset.range (2 * n + 2), h n j * (j : ℤ⟦X⟧) := by
    rw [H_sum, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.derivative_C_mul_X_pow]
    simp
  rw [← h2, h1, F_eval_one]

/-! ## The finite Jacobi identity -/

/-- **Finite Jacobi identity**:
`(q;q)_n^2 = Σ_{m ≤ n} (-1)^m (2m+1) q^{m(m+1)/2} [2n+1, n+1+m]_q`. -/
theorem finite_jacobi (n : ℕ) :
    E n ^ 2 = ∑ m ∈ Finset.range (n + 1),
      (-1) ^ m * (2 * m + 1 : ℤ⟦X⟧) * X ^ tr (m + 1) * G (2 * n + 1) (n + 1 + m) := by
  have r := raw n
  rw [show 2 * n + 2 = (n + 1) + (n + 1) by ring, Finset.sum_range_add,
    ← Finset.sum_range_reflect _ (n + 1), ← Finset.sum_add_distrib] at r
  have hterm : ∀ m ∈ Finset.range (n + 1),
      h n (n + 1 - 1 - m) * ((n + 1 - 1 - m : ℕ) : ℤ⟦X⟧) +
        h n (n + 1 + m) * ((n + 1 + m : ℕ) : ℤ⟦X⟧) =
      -(-1) ^ n * ((-1) ^ m * (2 * m + 1 : ℤ⟦X⟧) * X ^ tr (m + 1) *
        G (2 * n + 1) (n + 1 + m)) := by
    intro m hm
    have hm' := Finset.mem_range.1 hm
    obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
    rw [show m + k + 1 - 1 - m = k by omega]
    have he1 : e (m + k) k = tr (m + 1) := by
      rw [e, if_neg (by omega), show m + k + 1 - k = m + 1 by omega]
    have he2 : e (m + k) (m + k + 1 + m) = tr (m + 1) := by
      rw [e, if_pos (by omega), show m + k + 1 + m - (m + k) = m + 1 by omega]
    have hG : G (2 * (m + k) + 1) k = G (2 * (m + k) + 1) (m + k + 1 + m) := by
      rw [G_symm _ k (by omega)]; congr 1; omega
    rw [h, h, he1, he2, hG]
    have hs : (-1 : ℤ⟦X⟧) ^ (m + k + 1 + m) = -(-1) ^ k := by
      rw [show m + k + 1 + m = 2 * m + k + 1 by ring, pow_add, pow_add, pow_mul]; simp
    have hs2 : (-1 : ℤ⟦X⟧) ^ (m + k) * (-1) ^ m = (-1) ^ k := by
      rw [← pow_add, show m + k + m = 2 * m + k by ring, pow_add, pow_mul]; simp
    push_cast
    linear_combination (X ^ tr (m + 1) * G (2 * (m + k) + 1) (m + k + 1 + m) *
        (m + k + 1 + m : ℤ⟦X⟧)) * hs +
      ((2 * m + 1 : ℤ⟦X⟧) * X ^ tr (m + 1) * G (2 * (m + k) + 1) (m + k + 1 + m)) * hs2
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at r
  have hu : (-(-1) ^ n : ℤ⟦X⟧) ≠ 0 := neg_ne_zero.2 (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  apply mul_left_cancel₀ hu
  rw [r]; ring

/-! ## The limit: Jacobi's identity -/

/-- `∏_{i ≤ K} (1 - q^i)^3 ≡ Σ_{m ≤ K} (-1)^m (2m+1) q^{m(m+1)/2} (mod q^{K+1})`. -/
theorem jacobi_dvd (K : ℕ) :
    (X : ℤ⟦X⟧) ^ (K + 1) ∣ E K ^ 3 -
      ∑ m ∈ Finset.range (K + 1), (-1) ^ m * (2 * m + 1 : ℤ⟦X⟧) * X ^ tr (m + 1) := by
  have hsplit : E K ^ 3 -
      ∑ m ∈ Finset.range (K + 1), (-1) ^ m * (2 * m + 1 : ℤ⟦X⟧) * X ^ tr (m + 1) =
      ∑ m ∈ Finset.range (K + 1), ((-1) ^ m * (2 * m + 1 : ℤ⟦X⟧) * X ^ tr (m + 1)) *
        (G (2 * K + 1) (K + 1 + m) * E K - 1) := by
    rw [pow_succ, finite_jacobi K, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hsplit]
  apply Finset.dvd_sum
  intro m hm
  have hm' := Finset.mem_range.1 hm
  have hG := G_mul_E_cong (2 * K + 1) (K + 1 + m) (by omega) (by omega)
  rw [show 2 * K + 1 - (K + 1 + m) = K - m by omega] at hG
  have hS := E_stable (K - m) K (by omega)
  have hd : (X : ℤ⟦X⟧) ^ (K - m + 1) ∣ G (2 * K + 1) (K + 1 + m) * E K - 1 := by
    have : G (2 * K + 1) (K + 1 + m) * E K - 1 =
        (G (2 * K + 1) (K + 1 + m) * E (K - m) - 1) +
          G (2 * K + 1) (K + 1 + m) * (E K - E (K - m)) := by ring
    rw [this]; exact dvd_add hG (Dvd.dvd.mul_left hS _)
  have hle : K + 1 ≤ tr (m + 1) + (K - m + 1) := by have := le_tr m; omega
  calc (X : ℤ⟦X⟧) ^ (K + 1) ∣ X ^ tr (m + 1) * X ^ (K - m + 1) := by
        rw [← pow_add]; exact pow_dvd_pow _ hle
    _ ∣ _ := mul_dvd_mul (dvd_mul_left _ _) hd

/-- **Jacobi's identity**, coefficientwise: for `k ≤ K`, the coefficient of `q^k` in
`∏_{i=1}^{K} (1 - q^i)^3` is `Σ_m [k = m(m+1)/2] (-1)^m (2m+1)`. -/
theorem jacobi_coeff (K k : ℕ) (hk : k ≤ K) :
    coeff k (E K ^ 3) = ∑ m ∈ Finset.range (K + 1),
      if k = tr (m + 1) then (-1) ^ m * (2 * m + 1 : ℤ) else 0 := by
  have h0 := (X_pow_dvd_iff.1 (jacobi_dvd K)) k (by omega)
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  have : (-1 : ℤ⟦X⟧) ^ m * (2 * m + 1 : ℤ⟦X⟧) = C ((-1 : ℤ) ^ m * (2 * m + 1)) := by
    simp
  rw [this, coeff_C_mul_X_pow]

end OMA.Jacobi
end

namespace A000041.Rama
open PowerSeries Finset
open scoped PowerSeries.WithPiTopology

/-! `pentagonalSeries_mul_genFun` is copied from the merged reduction R1 by EmadY (PR 19989). -/
private theorem pentagonalSeries_mul_genFun :
    PowerSeries.pentagonalSeries ℤ * Nat.Partition.genFun (fun _ _ => (1 : ℤ)) = 1 := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hfactor : ∀ i : ℕ,
      (1 - X ^ (i + 1) : ℤ⟦X⟧) *
        ((1 : ℤ⟦X⟧) + ∑' j : ℕ, (1 : ℤ) • X ^ ((i + 1) * (j + 1))) = 1 := by
    intro i
    rw [mul_comm]
    set d := i + 1
    have hd : 0 < d := Nat.succ_pos i
    let f1 : ℕ → ℕ → ℤ := fun _ _ => 1
    set S : ℤ⟦X⟧ := 1 + ∑' j : ℕ, f1 (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1))
    have hS_coeff : ∀ m : ℕ, S.coeff m = if d ∣ m then 1 else 0 := by
      intro m
      have hsum := (Nat.Partition.summable_genFun_term f1 i).map_tsum _
        (PowerSeries.WithPiTopology.continuous_coeff ℤ m)
      have hadd : S.coeff m = (1 : ℤ⟦X⟧).coeff m +
          ∑' j : ℕ, (coeff m) (f1 (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1))) :=
        (map_add (coeff m) 1 _).trans (congrArg ((coeff m 1) + ·) hsum)
      rw [hadd, coeff_one]
      simp only [f1, one_smul, coeff_X_pow]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [↓reduceIte, dvd_zero]
        have : ∀ x : ℕ, 0 ≠ (i + 1) * (x + 1) := fun x => (Nat.mul_pos hd (Nat.succ_pos x)).ne
        simp [this]
      · simp only [hm0, ↓reduceIte, zero_add]
        by_cases hdm : d ∣ m
        · obtain ⟨q, rfl⟩ := hdm
          have hq : 0 < q := by
            rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq
            · simp at hm0
            · exact hq
          rw [if_pos ⟨q, rfl⟩, tsum_eq_single (q - 1)]
          · simp [d, Nat.sub_add_cancel hq]
          · intro b hb
            have : (i + 1) * q ≠ (i + 1) * (b + 1) := by
              intro heq
              have := Nat.eq_of_mul_eq_mul_left hd heq
              omega
            simp [d, this]
        · rw [if_neg hdm]
          convert tsum_zero with b
          have : m ≠ (i + 1) * (b + 1) := fun h => hdm ⟨b + 1, h⟩
          simp [this]
    ext m
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', hS_coeff]
    rcases eq_or_ne m 0 with rfl | hm0
    · have : ¬ d ≤ 0 := by omega
      simp [this]
    · simp only [coeff_one, hm0, ↓reduceIte]
      by_cases hdm : d ≤ m
      · rw [if_pos hdm, hS_coeff]
        by_cases h : d ∣ m
        · obtain ⟨q, rfl⟩ := h
          have hsub_dvd : d ∣ d * q - d := ⟨q - 1, (Nat.mul_sub_one d q).symm⟩
          rw [if_pos ⟨q, rfl⟩, if_pos hsub_dvd, sub_self]
        · have hsub_ndvd : ¬ d ∣ m - d := by
            rintro ⟨q, hq⟩
            exact h ⟨q + 1, by rw [Nat.mul_succ]; omega⟩
          rw [if_neg h, if_neg hsub_ndvd, sub_self]
      · have hndvd : ¬ d ∣ m := fun h => hdm (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h)
        simp [hdm, hndvd]
  have h1 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  have h2 := Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ))
  have hmul : HasProd (fun _ : ℕ => (1 : ℤ⟦X⟧))
      (PowerSeries.pentagonalSeries ℤ * Nat.Partition.genFun (fun _ _ => (1 : ℤ))) :=
    (h1.mul h2).congr fun s => Finset.prod_congr rfl fun i _ => hfactor i
  exact hmul.unique hasProd_one


noncomputable abbrev phi : ℤ⟦X⟧ := PowerSeries.pentagonalSeries ℤ

theorem dvd_phi_sub (K : ℕ) : (X : ℤ⟦X⟧) ^ (K + 1) ∣ phi - OMA.Jacobi.E K := by
  rw [X_pow_dvd_iff]
  intro m hm
  obtain ⟨s0, h0⟩ := Filter.eventually_atTop.mp (coeff_prod_one_sub_X_pow_eventually_eq ℤ m)
  obtain ⟨N, hN⟩ : ∃ N, s0 ⊆ range N ∧ K ≤ N := by
    refine ⟨max (s0.sup id + 1) K, fun x hx => mem_range.mpr ?_, le_max_right _ _⟩
    have : x ≤ s0.sup id := le_sup (f := id) hx
    omega
  have h1 := h0 (range N) hN.1
  have h2 := (X_pow_dvd_iff.mp (OMA.Jacobi.E_stable K N hN.2)) m hm
  rw [map_sub, sub_eq_zero] at h2 ⊢
  rw [← h2, ← h1]; rfl

theorem coeff_phi_cube (j : ℕ) : coeff j (phi ^ 3) =
    ∑ m ∈ range (j + 1), if j = OMA.Jacobi.tr (m + 1) then (-1) ^ m * (2 * m + 1 : ℤ) else 0 := by
  rw [← OMA.Jacobi.jacobi_coeff j j le_rfl, ← sub_eq_zero, ← map_sub]
  exact (X_pow_dvd_iff.mp ((dvd_phi_sub j).trans (sub_dvd_pow_sub_pow phi (OMA.Jacobi.E j) 3))) j
    (by omega)

/-- In characteristic `p`, a `p`-th power has coefficients only at multiples of `p`. -/
theorem coeff_pow_char (p : ℕ) [Fact p.Prime] (f : (ZMod p)⟦X⟧) (n : ℕ) (hn : ¬ p ∣ n) :
    coeff n (f ^ p) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
    rcases n with _ | n
    · exact absurd (dvd_zero p) hn
    · simp⟩
  have h : d⁄dX (ZMod p) (f ^ p) = 0 := by
    rw [Derivation.leibniz_pow]
    have : (p : (ZMod p)⟦X⟧) = 0 := by
      rw [← map_natCast (C (R := ZMod p)) p, ZMod.natCast_self, map_zero]
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  have h2 := congrArg (coeff m) h
  rw [coeff_derivative, map_zero] at h2
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact h3
  · exact absurd ((ZMod.natCast_eq_zero_iff (m + 1) p).mp (by exact_mod_cast h3)) hn

theorem congruence (p r : ℕ) [hp : Fact p.Prime] (hr : r < p)
    (h : ∀ n, (p : ℤ) ∣ coeff (p * n + r) (phi ^ (p - 1))) :
    ∀ m, p ∣ OMA.S_oeis_a000041.a (p * m + r) := by
  let c := Int.castRingHom (ZMod p)
  let F : ℤ⟦X⟧ := Nat.Partition.genFun (fun _ _ => (1 : ℤ))
  have hF (m : ℕ) : coeff m F = (OMA.S_oeis_a000041.a m : ℤ) := by
    simp only [F]
    rw [Nat.Partition.coeff_genFun]
    simp [OMA.S_oeis_a000041.a, Finsupp.prod]
  have e : phi ^ p * F = phi ^ (p - 1) := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
    have : p - 1 = q := by omega
    rw [this, hq, pow_succ, mul_assoc, pentagonalSeries_mul_genFun, mul_one]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h1 := congrArg (fun f => coeff (p * m + r) (PowerSeries.map c f)) e
    simp only [map_mul, map_pow] at h1
    have h0 : coeff (p * m + r) ((PowerSeries.map c phi) ^ (p - 1)) = 0 := by
      rw [← map_pow, coeff_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (h m)
    rw [h0, coeff_mul] at h1
    rw [sum_eq_single (0, p * m + r)] at h1
    · have c0 : coeff 0 ((PowerSeries.map c phi) ^ p) = 1 := by
        have : coeff 0 phi = 1 := by
          have h0 : pentagonal 0 = 0 := rfl
          rw [← h0, PowerSeries.coeff_pentagonalSeries_pentagonal]; rfl
        rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply,
          coeff_map, this, map_one, one_pow]
      rw [c0, one_mul, coeff_map, hF] at h1
      exact (ZMod.natCast_eq_zero_iff _ p).mp (by simpa [c] using h1)
    · rintro ⟨i, j⟩ hij ne
      have hs : i + j = p * m + r := mem_antidiagonal.mp hij
      by_cases hd : p ∣ i
      · obtain ⟨q, rfl⟩ := hd
        have hq0 : q ≠ 0 := by
          rintro rfl
          apply ne
          have : j = p * m + r := by omega
          rw [this]; rfl
        have hqm : q ≤ m := by
          by_contra hlt
          have : p * (m + 1) ≤ p * q := Nat.mul_le_mul_left p (by omega)
          rw [Nat.mul_succ] at this
          omega
        have hj : j = p * (m - q) + r := by
          have : p * m = p * q + p * (m - q) := by rw [← Nat.mul_add]; congr 1; omega
          omega
        have hz := ih (m - q) (by omega)
        rw [← hj] at hz
        have : coeff j (PowerSeries.map c F) = 0 := by
          rw [coeff_map, hF]
          have := (ZMod.natCast_eq_zero_iff (OMA.S_oeis_a000041.a j) p).mpr hz
          simpa [c] using this
        simp only [this, mul_zero]
      · simp only [coeff_pow_char p _ i hd, zero_mul]
    · intro hni
      exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (by simp)) hni

theorem sq_tr {j m : ℕ} (h : j = OMA.Jacobi.tr (m + 1)) : ((2 * m + 1 : ℤ)) ^ 2 = 8 * j + 1 := by
  have := OMA.Jacobi.two_tr m
  rw [← h] at this
  have : (2 : ℤ) * j = (m + 1) * m := by exact_mod_cast this
  linear_combination (-4) * this

theorem z5 : ∀ x y : ZMod 5, x ^ 2 + 3 * y ^ 2 = 0 → y = 0 := by decide
theorem z7 : ∀ x y : ZMod 7, x ^ 2 + y ^ 2 = 0 → y = 0 := by decide
theorem f5 : (5 : ZMod 5) = 0 := by decide
theorem f7 : (7 : ZMod 7) = 0 := by decide

theorem mod_five (m : ℕ) : 5 ∣ OMA.S_oeis_a000041.a (5 * m + 4) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine congruence 5 4 (by norm_num) (fun n => ?_) m
  rw [show (5 : ℕ) - 1 = 1 + 3 by norm_num, pow_add, pow_one, coeff_mul]
  refine dvd_sum fun ⟨i, j⟩ hij => ?_
  have hs : i + j = 5 * n + 4 := mem_antidiagonal.mp hij
  by_cases hi : i ∈ Set.range pentagonal
  · obtain ⟨k, hk⟩ := hi
    refine Dvd.dvd.mul_left ?_ _
    simp only
    rw [coeff_phi_cube]
    refine dvd_sum fun t _ => ?_
    split_ifs with ht
    · refine Dvd.dvd.mul_left ?_ _
      have h1 := sq_tr ht
      have h2 := two_mul_natCast_pentagonal k
      rw [hk] at h2
      have h3 : (6 * k - 1) ^ 2 + 3 * (2 * t + 1 : ℤ) ^ 2 = 5 * (24 * n + 20) := by
        have : (i : ℤ) + j = 5 * n + 4 := by exact_mod_cast hs
        linear_combination (-12) * h2 + 3 * h1 + 24 * this
      have h4 := z5
      have h5 := congrArg (Int.cast : ℤ → ZMod 5) h3
      push_cast at h5
      have h6 := f5
      rw [h6, zero_mul] at h5
      have h7 := h4 _ _ h5
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * t + 1 : ℤ) 5).mp (by push_cast; exact h7)
    · exact dvd_zero _
  · have : coeff i phi = 0 := coeff_pentagonalSeries_eq_zero ℤ hi
    simp only [this, zero_mul]; exact dvd_zero _

theorem mod_seven (m : ℕ) : 7 ∣ OMA.S_oeis_a000041.a (7 * m + 5) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine congruence 7 5 (by norm_num) (fun n => ?_) m
  rw [show (7 : ℕ) - 1 = 3 + 3 by norm_num, pow_add, coeff_mul]
  refine dvd_sum fun ⟨i, j⟩ hij => ?_
  have hs : i + j = 7 * n + 5 := mem_antidiagonal.mp hij
  simp only
  rw [coeff_phi_cube, coeff_phi_cube, sum_mul_sum]
  refine dvd_sum fun s _ => dvd_sum fun t _ => ?_
  split_ifs with hs' ht
  · refine Dvd.dvd.mul_left (Dvd.dvd.mul_left ?_ _) _
    have h1 := sq_tr hs'
    have h2 := sq_tr ht
    have h3 : (2 * s + 1 : ℤ) ^ 2 + (2 * t + 1 : ℤ) ^ 2 = 7 * (8 * n + 6) := by
      have : (i : ℤ) + j = 7 * n + 5 := by exact_mod_cast hs
      linear_combination h1 + h2 + 8 * this
    have h4 := z7
    have h5 := congrArg (Int.cast : ℤ → ZMod 7) h3
    push_cast at h5
    have h6 := f7
    rw [h6, zero_mul] at h5
    have h7 := h4 _ _ h5
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * t + 1 : ℤ) 7).mp (by push_cast; exact h7)
  all_goals simp

/-- The weights on the progression 35m+19 are coprime to 35. -/
theorem coprime_35 (m : ℕ) : (OMA.S_oeis_a000041.a (35 * m + 19) + 2).Coprime 35 := by
  have h5 := mod_five (7 * m + 3)
  have h7 := mod_seven (5 * m + 2)
  rw [show 5 * (7 * m + 3) + 4 = 35 * m + 19 by ring] at h5
  rw [show 7 * (5 * m + 2) + 5 = 35 * m + 19 by ring] at h7
  generalize OMA.S_oeis_a000041.a (35 * m + 19) = x at *
  rw [show 35 = 5 * 7 by norm_num]
  refine Nat.Coprime.mul_right ?_ ?_
  · exact ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega)).symm
  · exact ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega)).symm

/-- Strict growth of the partition numbers from index 1 (add a part equal to 1). -/
theorem a_lt_succ (n : ℕ) (hn : 1 ≤ n) : OMA.S_oeis_a000041.a n < OMA.S_oeis_a000041.a (n + 1) := by
  classical
  let f : Nat.Partition n → Nat.Partition (n + 1) := fun q =>
    { parts := 1 ::ₘ q.parts
      parts_pos := by
        intro i hi
        rcases Multiset.mem_cons.mp hi with rfl | hi
        · exact Nat.one_pos
        · exact q.parts_pos hi
      parts_sum := by rw [Multiset.sum_cons, q.parts_sum, add_comm] }
  have hf : Function.Injective f := by
    intro q q' e
    have := congrArg Nat.Partition.parts e
    exact Nat.Partition.ext ((Multiset.cons_inj_right 1).mp this)
  refine Fintype.card_lt_of_injective_of_notMem f hf (b := Nat.Partition.indiscrete (n + 1)) ?_
  rintro ⟨q, hq⟩
  have h1 : 1 ∈ (Nat.Partition.indiscrete (n + 1)).parts := by
    rw [← hq]; exact Multiset.mem_cons_self _ _
  rw [Nat.Partition.indiscrete_parts (by omega)] at h1
  have := Multiset.mem_singleton.mp h1
  omega

theorem a_strictMono {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    OMA.S_oeis_a000041.a i < OMA.S_oeis_a000041.a j := by
  induction j, hij using Nat.le_induction with
  | base => exact a_lt_succ i hi
  | succ j hj ih => exact ih.trans (a_lt_succ j (by omega))

end A000041.Rama

#print axioms A000041.Rama.coprime_35
#print axioms A000041.Rama.a_strictMono
