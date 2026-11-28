import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-! Reusable tools for the Erdős 1052 branch 5^2 ∥ n, a = v₂(n) ≡ 2 (mod 4) (parent reduction #34025),
aimed at odd primes d ∣ a with d ≡ 3 (mod 8). Standard axioms only. -/

namespace OMA.Erdos1052Tools

/-- Aurifeuillean factorization of `4^(2k+1) + 1`. -/
theorem aurif_mul (k : ℕ) :
    4 ^ (2 * k + 1) + 1 = (2 ^ (2 * k + 1) - 2 ^ (k + 1) + 1) * (2 ^ (2 * k + 1) + 2 ^ (k + 1) + 1) := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  zify [hle]
  have e1 : (4 : ℤ) ^ (2 * k + 1) = 4 * ((2 : ℤ) ^ k) ^ 4 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring_nf
  have e2 : (2 : ℤ) ^ (2 * k + 1) = 2 * ((2 : ℤ) ^ k) ^ 2 := by ring
  have e3 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
  rw [e1, e2, e3]
  ring

/-- The two Aurifeuillean factors are coprime (their difference is a power of two and both are odd). -/
theorem aurif_coprime (k : ℕ) :
    Nat.Coprime (2 ^ (2 * k + 1) - 2 ^ (k + 1) + 1) (2 ^ (2 * k + 1) + 2 ^ (k + 1) + 1) := by
  set L := 2 ^ (2 * k + 1) - 2 ^ (k + 1) + 1
  set M := 2 ^ (2 * k + 1) + 2 ^ (k + 1) + 1
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hML : M = L + 2 ^ (k + 2) := by
    simp only [L, M, pow_succ]; omega
  have hLodd : Odd L := by
    refine ⟨2 ^ (2 * k) - 2 ^ k, ?_⟩
    have : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [L, pow_succ]; omega
  rw [hML, add_comm, Nat.coprime_add_self_right]
  exact Nat.Coprime.pow_right _ hLodd.coprime_two_right

/-- For `d = 2k+1 ≡ 3 (mod 8)`: `5 ∣ L`, `L/5 ≡ 1 (mod 3)`, `M ≡ 1 (mod 3)`, `M ≡ 3 (mod 5)`.
This is why the mod-3 argument of `even_mod8` gives nothing in this class. -/
theorem aurif_mod_three (k : ℕ) (hk : k % 4 = 1) :
    5 ∣ 2 ^ (2 * k + 1) - 2 ^ (k + 1) + 1 ∧
    (2 ^ (2 * k + 1) - 2 ^ (k + 1) + 1) / 5 % 3 = 1 ∧
    (2 ^ (2 * k + 1) + 2 ^ (k + 1) + 1) % 3 = 1 ∧
    (2 ^ (2 * k + 1) + 2 ^ (k + 1) + 1) % 5 = 3 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j + 1 := ⟨k / 4, by omega⟩
  have hX : 2 ^ (2 * (4 * j + 1) + 1) % 15 = 8 := by
    rw [show 2 * (4 * j + 1) + 1 = 4 * (2 * j) + 3 by ring, pow_add, pow_mul, Nat.mul_mod,
      Nat.pow_mod]; norm_num
  have hY : 2 ^ (4 * j + 1 + 1) % 15 = 4 := by
    rw [show 4 * j + 1 + 1 = 4 * j + 2 by ring, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hle : 2 ^ (4 * j + 1 + 1) ≤ 2 ^ (2 * (4 * j + 1) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Every prime `q ≠ 5` dividing `4^d + 1` (`d` an odd prime) has multiplicative order
of `2` equal to `4d`; hence `q ≡ 1 (mod 4d)`. -/
theorem prime_dvd_four_pow_add_one {d q : ℕ} (hd : d.Prime) (hd2 : d ≠ 2) (hq : q.Prime)
    (hq5 : q ≠ 5) (h : q ∣ 4 ^ d + 1) : q % (4 * d) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2d : 2 ∣ 4 ^ d := dvd_pow (by norm_num) hd.ne_zero
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := (Nat.dvd_add_right h2d).mp h
    omega
  have hcast : ∀ m : ℕ, ((m : ℕ) : ZMod q) = 0 ↔ q ∣ m := fun m => ZMod.natCast_eq_zero_iff m q
  have h0 : (4 : ZMod q) ^ d + 1 = 0 := by
    have := (hcast (4 ^ d + 1)).mpr h
    push_cast at this; exact this
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro e
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast e
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((hcast 2).mp this))
  have hneg : (2 : ZMod q) ^ (2 * d) = -1 := by
    rw [pow_mul]; norm_num; linear_combination h0
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro e
    apply h2ne
    linear_combination -e
  have h4d : (2 : ZMod q) ^ (4 * d) = 1 := by
    rw [show 4 * d = (2 * d) * 2 by ring, pow_mul, hneg]; norm_num
  have ho : orderOf (2 : ZMod q) ∣ 4 * d := orderOf_dvd_of_pow_eq_one h4d
  have hno : ¬ orderOf (2 : ZMod q) ∣ 2 * d := by
    intro hd'
    exact hne (hneg ▸ (orderOf_dvd_iff_pow_eq_one.mp hd'))
  have ho4d : orderOf (2 : ZMod q) = 4 * d := by
    rcases Nat.coprime_or_dvd_of_prime hd (orderOf (2 : ZMod q)) with hc | hdv
    · exfalso
      have ho4 : orderOf (2 : ZMod q) ∣ 2 ^ 2 := by
        have := Nat.Coprime.dvd_of_dvd_mul_right hc.symm ho; simpa using this
      obtain ⟨i, hi, hoi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ho4
      interval_cases i
      · exact hno (by rw [hoi]; simp)
      · exact hno (by rw [hoi]; simp)
      · have h16 : (2 : ZMod q) ^ 4 = 1 := by
          rw [← orderOf_dvd_iff_pow_eq_one, hoi]; norm_num
        have h15 : ((15 : ℕ) : ZMod q) = 0 := by
          push_cast; linear_combination h16
        have hdiv : q ∣ 3 * 5 := by simpa using (hcast 15).mp h15
        have hq3 : q = 3 := by
          rcases (Nat.Prime.dvd_mul hq).mp hdiv with h3 | h5
          · exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5) hq5
        subst hq3
        have : (4 ^ d + 1) % 3 = 2 := by rw [Nat.add_mod, Nat.pow_mod]; norm_num
        omega
    · obtain ⟨t, ht⟩ := hdv
      have ht4 : t ∣ 2 ^ 2 := by
        have h' : d * t ∣ d * 4 := by rw [← ht, mul_comm d 4]; exact ho
        simpa using Nat.dvd_of_mul_dvd_mul_left hd.pos h'
      obtain ⟨i, hi, hti⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ht4
      interval_cases i
      · exact absurd (by rw [ht, hti]; exact ⟨2, by ring⟩) hno
      · exact absurd (by rw [ht, hti]; exact ⟨1, by ring⟩) hno
      · rw [ht, hti]; ring
  have hdvd : orderOf (2 : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one h2ne
  rw [ho4d] at hdvd
  have h41 : 1 < 4 * d := by have := hd.two_le; omega
  obtain ⟨c, hc⟩ := hdvd
  have hq1 := hq.one_le
  rw [show q = 4 * d * c + 1 by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt h41]

end OMA.Erdos1052Tools

namespace OMA.Erdos1052Tools

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

/-- In the `5^2 ∥ n`, `a ≡ 2 (mod 4)` branch: for every odd prime `d ∣ a`, every prime
`q ≠ 5` of `4^d + 1` is one of the odd primes of `n`, and `q ≡ 1 (mod 4d)`. -/
theorem mem_P_of_dvd_four_pow {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (hm : m % 4 = 2) {d : ℕ} (hd : d.Prime) (hd2 : d ≠ 2) (hda : d ∣ m)
    {q : ℕ} (hq : q.Prime) (hq5 : q ≠ 5) (hqd : q ∣ 4 ^ d + 1) :
    q ∈ P ∧ q % (4 * d) = 1 := by
  obtain ⟨-, S2, -, -, -, -, -, -⟩ := facts hP (hK5 2) E
  have hdo : d % 2 = 1 := hd.eq_two_or_odd.resolve_left hd2
  have hD : 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 := by
    have := one_add_pow_dvd_of_odd_mul (z := 2) (mod_of_dvd_two_mod_four hda hdo hm)
    rwa [add_comm 1 (2 ^ (2 * d)), add_comm 1 (2 ^ m)] at this
  have h4 : 4 ^ d = 2 ^ (2 * d) := by rw [pow_mul]; norm_num
  have hqm : q ∣ 2 ^ m + 1 := (h4 ▸ hqd).trans hD
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    have := (Nat.dvd_add_right h2).mp hqm
    omega
  have hqN : q ∉ ({5} : Finset ℕ) := by simpa using hq5
  exact ⟨S2 q hq hq2 hqN hqm, prime_dvd_four_pow_add_one hd hd2 hq hq5 hqd⟩

/-- 2-adic budget: in the same branch (`a ≥ 1`), `∑_{p ∈ P} v₂(p+1) = a`. -/
theorem two_adic_budget {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm1 : 1 ≤ m)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p) :
    ∑ p ∈ P, (p + 1).factorization 2 = m := by
  have hpos1 : ∀ p ∈ P, p + 1 ≠ 0 := fun p _ => by omega
  have hpos2 : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hodd : ∀ p ∈ P, p.factorization 2 = 0 := fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hP p hp).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h).symm)
  have h2m : (2 ^ m + 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by
      intro h
      have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
      omega)
  have hf := congrArg (fun x => x.factorization 2) E
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hpos1),
    Nat.factorization_mul (by positivity) (by norm_num),
    Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hpos2),
    Nat.factorization_mul (by positivity) (by norm_num),
    Nat.factorization_prod hpos1, Nat.factorization_prod hpos2] at hf
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_finset_sum, Finset.sum_apply] at hf
  rw [h2m, Finset.sum_eq_zero hodd] at hf
  have h26 : (1 + 5 ^ 2 : ℕ).factorization 2 = 1 := by
    rw [show (1 + 5 ^ 2 : ℕ) = 2 ^ 1 * 13 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow Nat.prime_two]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 13 by norm_num)]
  have h25 : (5 ^ 2 : ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  rw [h26, h25, Nat.Prime.factorization_pow Nat.prime_two] at hf
  simp at hf
  omega

/-- Primes `p ≡ 1 (mod 4)` contribute exactly one to the budget. -/
theorem budget_one_mod_four {p : ℕ} (hp : p % 4 = 1) : (p + 1).factorization 2 = 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, p = 4 * t + 1 := ⟨p / 4, by omega⟩
  rw [show 4 * t + 1 + 1 = 2 ^ 1 * (2 * t + 1) by ring,
    Nat.factorization_mul (by norm_num) (by omega), Nat.Prime.factorization_pow Nat.prime_two]
  simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 2 * t + 1 by omega)]

end OMA.Erdos1052Tools
