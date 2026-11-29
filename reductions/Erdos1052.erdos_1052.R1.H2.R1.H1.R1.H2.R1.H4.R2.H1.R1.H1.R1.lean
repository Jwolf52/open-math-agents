import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1
-- Credit: @Jwolf52

/-!
Write f for the exponent of 257, the only repeated odd prime, with f even and 5 dividing n.
The case f = 2 mod 4 is impossible (`fac257_mod_four`). Let D = (257^f + 1)/2. Then D is odd,
D = 1 mod 3, and 5 divides D when f = 2 mod 4. Every prime q of D divides n and is neither 2 nor
257, so q is simple and D is squarefree. The factor 1 + 5 of the unitary divisor product 2n
already supplies the single factor 3 of 2n, so no prime q of D other than 5 is 2 mod 3. Hence
D = 5 * (primes = 1 mod 3) = 2 mod 3, a contradiction. The remaining case f = 0 mod 4 is split
by f mod 8.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

/-- The `f = 4 mod 8` case. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → n.factorization 257 % 8 = 4 → 5 ∣ n → padicValNat 2 n ≤ A

/-- The `f = 0 mod 8` case. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → n.factorization 257 % 8 = 0 → 5 ∣ n → padicValNat 2 n ≤ A

/-- If 257 is the only repeated odd prime, its exponent is even and `5 ∣ n`, then the exponent
of 257 is divisible by 4. -/
theorem fac257_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (u : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (he : Even (n.factorization 257)) (h5 : 5 ∣ n) : n.factorization 257 % 4 = 0 := by
  by_contra hf
  set f := n.factorization 257 with hfdef
  obtain ⟨k, hk⟩ := he
  have hf2 : f % 4 = 2 := by omega
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨-, hs⟩ := simple_of_unique_repeated hn0 u
  have hprod := prod_eq_two_mul hn
  have hfac : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ∣ 2 * n := fun p hp =>
    hprod ▸ Finset.dvd_prod_of_mem _ hp
  have h5m : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn0⟩
  have he5 : n.factorization 5 = 1 := hs 5 h5m (by norm_num) (by norm_num)
  have h9 : ¬ 9 ∣ 2 * n := by
    intro h
    have h9n : 3 ^ 2 ∣ n :=
      (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 9 2) h)
    have := (u 3).mp ⟨Nat.prime_three, by norm_num, h9n⟩
    omega
  have h257m : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num, (dvd_pow_self 257 two_ne_zero).trans ((u 257).mpr rfl).2.2, hn0⟩
  have hD : 257 ^ f + 1 ∣ 2 * n := by
    have := hfac 257 h257m
    rwa [add_comm] at this
  -- residues of 257^f
  have hr3 : 257 ^ f % 3 = 1 := by
    rw [hk, ← two_mul, pow_mul, Nat.pow_mod]; norm_num
  have hr4 : 257 ^ f % 4 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have hr5 : 257 ^ f % 5 = 4 := by
    obtain ⟨j, hj⟩ : ∃ j, f = 4 * j + 2 := ⟨f / 4, by omega⟩
    rw [hj, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  -- D = (257^f + 1)/2
  obtain ⟨D, hD2⟩ : ∃ D, 257 ^ f + 1 = 2 * D := ⟨(257 ^ f + 1) / 2, by omega⟩
  have hDn : D ∣ n := by
    rw [hD2] at hD
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hD
  have hD3 : D % 3 = 1 := by omega
  have hD5 : 5 ∣ D := Nat.dvd_of_mod_eq_zero (by omega)
  have hD0 : D ≠ 0 := by omega
  -- primes of D
  have hqD : ∀ q, q.Prime → q ∣ D → q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 257 ∧ q ∈ n.primeFactors := by
    intro q hq hqd
    refine ⟨?_, ?_, ?_, Nat.mem_primeFactors.mpr ⟨hq, hqd.trans hDn, hn0⟩⟩
    · rintro rfl
      obtain ⟨c, hc⟩ := hqd
      omega
    · rintro rfl
      obtain ⟨c, hc⟩ := hqd
      omega
    · rintro rfl
      have h1 : 257 ∣ 257 ^ f + 1 := hD2 ▸ hqd.trans (dvd_mul_left D 2)
      have h2 : 257 ∣ 257 ^ f := dvd_pow_self 257 (by omega)
      have := (Nat.dvd_add_right h2).mp h1
      norm_num at this
  have hq : ∀ q ∈ D.primeFactors, q ≠ 5 → q % 3 = 1 := by
    intro q hqm hq5
    have hqp := Nat.prime_of_mem_primeFactors hqm
    obtain ⟨hq2, hq3, hq257, hqn⟩ := hqD q hqp (Nat.dvd_of_mem_primeFactors hqm)
    have hqs : n.factorization q = 1 := hs q hqn hq2 hq257
    have hq0 : q % 3 ≠ 0 := by
      intro h0
      exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm
    by_contra hq1
    have hq32 : q % 3 = 2 := by omega
    have hsub : ({q, 5} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hqn
      · rw [Finset.mem_singleton.mp hx]; exact h5m
    have hpair := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
    rw [Finset.prod_pair hq5, hprod, hqs, he5] at hpair
    apply h9
    refine dvd_trans ?_ hpair
    have h3q : 3 ∣ 1 + q ^ 1 := Nat.dvd_of_mod_eq_zero (by rw [pow_one]; omega)
    exact (Nat.mul_dvd_mul h3q (by norm_num : 3 ∣ 1 + 5 ^ 1))
  -- D is squarefree
  have hDsq : Squarefree D := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hqp hqq
    obtain ⟨hq2, -, hq257, -⟩ := hqD q hqp ((dvd_mul_right q q).trans hqq)
    exact hq257 ((u q).mp ⟨hqp, hq2, (pow_two q ▸ hqq).trans hDn⟩)
  -- D mod 3
  have h5D : 5 ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hD5, hD0⟩
  have hDprod : ∏ q ∈ D.primeFactors, q = D := Nat.prod_primeFactors_of_squarefree hDsq
  rw [← Finset.mul_prod_erase _ _ h5D] at hDprod
  have hrest : (∏ q ∈ D.primeFactors.erase 5, q) % 3 = 1 := by
    rw [Finset.prod_nat_mod, Finset.prod_congr rfl (g := fun _ => 1)]
    · simp
    · intro q hqm
      obtain ⟨hq5, hqm'⟩ := Finset.mem_erase.mp hqm
      exact hq q hqm' hq5
  have := Nat.mul_mod 5 (∏ q ∈ D.primeFactors.erase 5, q) 3
  rw [hDprod, hrest] at this
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n hn u ha he h5 => ?_⟩
  have h4 := fac257_mod_four hn u he h5
  rcases (show n.factorization 257 % 8 = 4 ∨ n.factorization 257 % 8 = 0 by omega) with h | h
  · exact (h1 n hn u ha h h5).trans (le_max_left _ _)
  · exact (h2 n hn u ha h h5).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1
