import RamaMod
import Mathlib.RingTheory.PowerSeries.Trunc

namespace A000041.PT
open PowerSeries Finset

/-- Evaluate the argument before use (keeps kernel reduction from repeating work). -/
def force {α : Type} (y : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun k _ => f (k + 1)) y

theorem force_eq {α : Type} (y : ℕ) (f : ℕ → α) : force y f = f y := by cases y <;> rfl

theorem a_succ_le (n : ℕ) : OMA.S_oeis_a000041.a (n + 1) ≤ 2 * OMA.S_oeis_a000041.a n := by
  classical
  have ex : ∀ q : Nat.Partition (n + 1), ∃ m, m ∈ q.parts := by
    intro q
    by_contra h
    push Not at h
    have : q.parts = 0 := Multiset.eq_zero_of_forall_notMem h
    have hs := q.parts_sum
    rw [this] at hs
    simp at hs
  choose m hm using ex
  let f : Nat.Partition (n + 1) → Nat.Partition n × Bool := fun q =>
    if h : 1 ∈ q.parts then
      (⟨q.parts.erase 1, fun hi => q.parts_pos (Multiset.mem_of_mem_erase hi), by
        have := Multiset.sum_erase h
        have := q.parts_sum
        omega⟩, true)
    else
      (⟨Multiset.replicate (m q - 1) 1 + q.parts.erase (m q), fun {i} hi => by
        rcases Multiset.mem_add.mp hi with h | h
        · rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos
        · exact q.parts_pos (Multiset.mem_of_mem_erase h), by
        have := Multiset.sum_erase (hm q)
        have := q.parts_sum
        have := q.parts_pos (hm q)
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        omega⟩, false)
  have hf : Function.Injective f := by
    intro q q' e
    apply Nat.Partition.ext
    by_cases h : 1 ∈ q.parts <;> by_cases h' : 1 ∈ q'.parts
    · simp only [f, dif_pos h, dif_pos h', Prod.mk.injEq, and_true] at e
      have e' := congrArg Nat.Partition.parts e
      simp only at e'
      rw [← Multiset.cons_erase h, ← Multiset.cons_erase h', e']
    · simp [f, dif_pos h, dif_neg h'] at e
    · simp [f, dif_neg h, dif_pos h'] at e
    · simp only [f, dif_neg h, dif_neg h', Prod.mk.injEq, and_true] at e
      have e' := congrArg Nat.Partition.parts e
      simp only at e'
      have n1 : ∀ r : Nat.Partition (n + 1), 1 ∉ r.parts → 1 ∉ r.parts.erase (m r) :=
        fun r hr hi => hr (Multiset.mem_of_mem_erase hi)
      have c := congrArg (Multiset.count 1) e'
      simp only [Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_eq_zero_of_notMem (n1 q h), Multiset.count_eq_zero_of_notMem (n1 q' h'),
        add_zero] at c
      have p1 := q.parts_pos (hm q)
      have p2 := q'.parts_pos (hm q')
      have mm : m q = m q' := by omega
      rw [mm] at e'
      have e2 := add_left_cancel e'
      rw [← Multiset.cons_erase (hm q), ← Multiset.cons_erase (hm q'), mm, e2]
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_bool] at this
  unfold OMA.S_oeis_a000041.a
  omega

/-- Generalized pentagonal exponents by their natural index. -/
def pm (j : ℕ) : ℕ := (j + 1) * (3 * j + 2) / 2
def pp (j : ℕ) : ℕ := (j + 1) * (3 * j + 4) / 2

/-- The sums of the positive and of the negative pentagonal terms (`b` bits for each slot). -/
def qpos (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => if j % 2 = 1 then qpos b j + (2^(b * pm j) + 2^(b * pp j)) else qpos b j
def qneg (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if j % 2 = 1 then qneg b j else qneg b j + (2^(b * pm j) + 2^(b * pp j))

theorem pm_eq (j : ℕ) : pm j = pentagonal ((j : ℤ) + 1) := by
  have h := two_mul_natCast_pentagonal ((j : ℤ) + 1)
  have e : 2 * pentagonal ((j : ℤ) + 1) = (j + 1) * (3 * j + 2) := by
    zify; rw [h]; ring
  unfold pm; omega

theorem pp_eq (j : ℕ) : pp j = pentagonal (-((j : ℤ) + 1)) := by
  have h := two_mul_natCast_pentagonal_neg ((j : ℤ) + 1)
  have e : 2 * pentagonal (-((j : ℤ) + 1)) = (j + 1) * (3 * j + 4) := by
    zify; rw [h]; ring
  unfold pp; omega

theorem q_sum (b J : ℕ) : (qpos b J : ℤ) - qneg b J =
    ∑ k ∈ Icc (-(J : ℤ)) J, ((Int.negOnePow k : ℤˣ) : ℤ) * (2 ^ b) ^ pentagonal k := by
  induction J with
  | zero =>
    have : pentagonal 0 = 0 := rfl
    simp [qpos, qneg, this]
  | succ J ih =>
    have hI : Icc (-((J + 1 : ℕ) : ℤ)) ((J + 1 : ℕ) : ℤ) =
        insert (-((J : ℤ) + 1)) (insert ((J : ℤ) + 1) (Icc (-(J : ℤ)) J)) := by
      ext k; simp only [mem_insert, mem_Icc]; push_cast; omega
    rw [hI, sum_insert, sum_insert, ← ih, ← pm_eq, ← pp_eq, Int.negOnePow_neg]
    · have e1 : ((2 : ℤ) ^ b) ^ pm J = ((2 ^ (b * pm J) : ℕ) : ℤ) := by push_cast; rw [pow_mul]
      have e2 : ((2 : ℤ) ^ b) ^ pp J = ((2 ^ (b * pp J) : ℕ) : ℤ) := by push_cast; rw [pow_mul]
      rw [e1, e2]
      by_cases h : J % 2 = 1
      · have hs : Int.negOnePow ((J : ℤ) + 1) = 1 := Int.negOnePow_even _ (by
          rw [Int.even_iff]; omega)
        simp only [qpos, qneg, if_pos h, hs]; push_cast; ring
      · have hs : Int.negOnePow ((J : ℤ) + 1) = -1 := Int.negOnePow_odd _ (by
          rw [Int.odd_iff]; omega)
        simp only [qpos, qneg, if_neg h, hs]; push_cast; ring
    · simp only [mem_Icc]; omega
    · simp only [mem_insert, mem_Icc]; omega

theorem phi_eval (b N J : ℕ) (hJ : 2 * N ≤ (J + 1) * (3 * J + 2)) :
    ((2 : ℤ) ^ b) ^ N ∣ (∑ g ∈ range N, coeff g (A000041.Rama.phi) * (2 ^ b) ^ g) -
      ((qpos b J : ℤ) - qneg b J) := by
  classical
  rw [q_sum]
  let K := Icc (-(J : ℤ)) J
  have e : ∑ g ∈ range N, coeff g (A000041.Rama.phi) * ((2 : ℤ) ^ b) ^ g =
      ∑ k ∈ K.filter (fun k => pentagonal k < N),
        ((Int.negOnePow k : ℤˣ) : ℤ) * (2 ^ b) ^ pentagonal k := by
    have inj : Set.InjOn pentagonal ((K.filter fun k => pentagonal k < N) : Set ℤ) :=
      fun x _ y _ h => pentagonal_injective h
    have : ∑ k ∈ K.filter (fun k => pentagonal k < N),
        ((Int.negOnePow k : ℤˣ) : ℤ) * (2 ^ b) ^ pentagonal k =
        ∑ k ∈ K.filter (fun k => pentagonal k < N),
          (fun g => coeff g (A000041.Rama.phi) * ((2 : ℤ) ^ b) ^ g) (pentagonal k) := by
      refine sum_congr rfl fun k _ => ?_
      simp only [A000041.Rama.phi]
      rw [coeff_pentagonalSeries_pentagonal]; rfl
    rw [this, ← sum_image (g := pentagonal)
      (f := fun g => coeff g (A000041.Rama.phi) * ((2 : ℤ) ^ b) ^ g) inj]
    symm
    apply sum_subset
    · intro g hg
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hg
      exact mem_range.mpr (mem_filter.mp hk).2
    · intro g hg hn
      have : g ∉ Set.range pentagonal := by
        rintro ⟨k, rfl⟩
        apply hn
        refine mem_image.mpr ⟨k, mem_filter.mpr ⟨?_, mem_range.mp hg⟩, rfl⟩
        have h2 := two_mul_natCast_pentagonal k
        have hlt : (pentagonal k : ℤ) < N := by exact_mod_cast mem_range.mp hg
        have hJ' : (2 * N : ℤ) ≤ (J + 1) * (3 * J + 2) := by exact_mod_cast hJ
        refine mem_Icc.mpr ⟨?_, ?_⟩
        · by_contra hc
          have : k ≤ -(J : ℤ) - 1 := by omega
          nlinarith
        · by_contra hc
          have : (J : ℤ) + 1 ≤ k := by omega
          nlinarith
      rw [coeff_pentagonalSeries_eq_zero ℤ this, zero_mul]
  rw [e, ← sum_filter_add_sum_filter_not K (fun k => pentagonal k < N), sub_add_cancel_left,
    dvd_neg]
  refine dvd_sum fun k hk => Dvd.dvd.mul_left (pow_dvd_pow _ ?_) _
  exact not_lt.mp (mem_filter.mp hk).2

/-- The packed partition numbers are inverse to the packed pentagonal series. -/
theorem packed (b N : ℕ) (hN : 0 < N) : ((2 : ℤ) ^ b) ^ N ∣
    (∑ i ∈ range N, (OMA.S_oeis_a000041.a i : ℤ) * (2 ^ b) ^ i) *
      (∑ g ∈ range N, coeff g (A000041.Rama.phi) * (2 ^ b) ^ g) - 1 := by
  let F : ℤ⟦X⟧ := Nat.Partition.genFun (fun _ _ => (1 : ℤ))
  have hF (m : ℕ) : coeff m F = (OMA.S_oeis_a000041.a m : ℤ) := by
    simp only [F]
    rw [Nat.Partition.coeff_genFun]
    simp [OMA.S_oeis_a000041.a, Finsupp.prod]
  have hd : (Polynomial.X : Polynomial ℤ) ^ N ∣
      trunc N F * trunc N A000041.Rama.phi - 1 := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have h1 := coeff_mul_eq_coeff_trunc_mul_trunc F A000041.Rama.phi hd
    rw [mul_comm F, A000041.Rama.pentagonalSeries_mul_genFun] at h1
    rw [← Polynomial.coeff_coe, Polynomial.coe_sub, Polynomial.coe_mul, map_sub, ← h1,
      Polynomial.coe_one, sub_self]
  have h := map_dvd (Polynomial.evalRingHom ((2 : ℤ) ^ b)) hd
  simp only [map_pow, map_sub, map_mul, map_one, Polynomial.coe_evalRingHom, Polynomial.eval_X] at h
  have ev (f : ℤ⟦X⟧) : (trunc N f).eval ((2 : ℤ) ^ b) =
      ∑ i ∈ range N, coeff i f * (2 ^ b) ^ i := by
    rw [Polynomial.eval, eval₂_trunc_eq_sum_range]
    rfl
  rw [ev, ev] at h
  simpa only [hF] using h

theorem digit (a : ℕ → ℕ) (x : ℕ) (n N : ℕ) (hn : n < N) (h : ∀ i ≤ n, a i < x) :
    (∑ i ∈ range N, a i * x ^ i) / x ^ n % x = a n := by
  have x0 : 0 < x := (Nat.zero_le _).trans_lt (h 0 (Nat.zero_le _))
  have low : ∀ m ≤ n, ∑ i ∈ range m, a i * x ^ i < x ^ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, pow_succ]
      have := ih (by omega)
      have := h m (by omega)
      have : (a m + 1) * x ^ m ≤ x * x ^ m := Nat.mul_le_mul_right _ this
      nlinarith
  have split : ∑ i ∈ range N, a i * x ^ i =
      (∑ i ∈ range n, a i * x ^ i) + x ^ n * (a n + x * ∑ i ∈ range (N - n - 1),
        a (n + 1 + i) * x ^ i) := by
    rw [show N = n + 1 + (N - n - 1) by omega, sum_range_add, sum_range_succ,
      show n + 1 + (N - n - 1) - n - 1 = N - n - 1 by omega, mul_add, mul_sum, mul_sum, add_assoc]
    congr 1
    congr 1
    · ring
    · refine sum_congr rfl fun i _ => ?_
      rw [pow_add, pow_succ]; ring
  rw [split, Nat.add_mul_div_left _ _ (pow_pos x0 n), Nat.div_eq_of_lt (low n le_rfl), zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h n le_rfl)]

/-- A number `y` that passes the inverse test and has free top bits holds the partition numbers. -/
theorem certified (b N J y : ℕ) (hb : 1 < b) (hN : 0 < N)
    (hJ : 2 * N ≤ (J + 1) * (3 * J + 2)) (hy : y < (2 ^ b) ^ N)
    (inv : y * qpos b J % (2 ^ b) ^ N = (y * qneg b J + 1) % (2 ^ b) ^ N)
    (top : ∀ n < N, y / (2 ^ b) ^ n % 2 ^ b < 2 ^ (b - 1)) :
    ∀ n < N, OMA.S_oeis_a000041.a n = y / (2 ^ b) ^ n % 2 ^ b := by
  let x := 2 ^ b
  let S := ∑ i ∈ range N, OMA.S_oeis_a000041.a i * x ^ i
  have hx : 2 * 2 ^ (b - 1) = 2 ^ b := by
    rw [← pow_succ']; congr 1; omega
  -- congruence of `S` and `y`
  have hmod : S % x ^ N = y := by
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
      generalize (∑ g ∈ range N, coeff g (A000041.Rama.phi) * ((2 : ℤ) ^ b) ^ g) = P at h1 h2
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
  have bound : ∀ n < N, OMA.S_oeis_a000041.a n < 2 ^ (b - 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have hlt : ∀ i ≤ n, OMA.S_oeis_a000041.a i < x := by
        intro i hi
        rcases Nat.lt_or_ge i n with h | h
        · have := ih i h (by omega); simp only [x]; omega
        · have hin : i = n := by omega
          subst hin
          rcases i with _ | i
          · have : OMA.S_oeis_a000041.a 0 = 1 := by decide +kernel
            rw [this]; exact Nat.one_lt_two_pow (by omega)
          · have h1 := a_succ_le i
            have h2 := ih i (by omega) (by omega)
            simp only [x]; omega
      have := digit OMA.S_oeis_a000041.a x n N hn hlt
      rw [← this, same n hn]
      exact top n hn
  intro n hn
  rw [← digit OMA.S_oeis_a000041.a x n N hn fun i hi => by
    have := bound i (by omega); simp only [x]; omega]
  exact same n hn

end A000041.PT
#print axioms A000041.PT.certified
