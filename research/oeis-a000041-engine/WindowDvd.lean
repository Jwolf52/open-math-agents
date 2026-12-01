import Mathlib
open Finset

theorem prod_dvd (A : Finset ℕ) (N L i : ℕ) (hA : ∀ j ∈ A, N ≤ j ∧ j ≤ N + L) (hi : i ∈ A) :
    (∏ j ∈ A.erase i, ((i : ℤ) - j)) ∣ (L.factorial : ℤ) := by
  classical
  have hiN := hA i hi
  have key : ∀ (s : Finset ℕ) (m : ℕ), (∀ x ∈ s, 1 ≤ x ∧ x ≤ m) → (∏ x ∈ s, x) ∣ m.factorial := by
    intro s m h
    rw [← Finset.prod_Ico_id_eq_factorial]
    exact Finset.prod_dvd_prod_of_subset _ _ _ fun x hx => mem_Ico.mpr ⟨(h x hx).1, Nat.lt_succ_of_le (h x hx).2⟩
  let lo := (A.erase i).filter (· < i)
  let hi' := (A.erase i).filter (fun j => ¬ j < i)
  have e1 : (∏ j ∈ lo, (i - j)) ∣ (i - N).factorial := by
    have inj : Set.InjOn (fun j => i - j) (lo : Set ℕ) := by
      intro a ha b hb hab
      have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2
      simp only at hab; omega
    rw [← Finset.prod_image (f := fun x => x) inj]
    apply key
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    have h1 := (mem_filter.mp hj).2
    have h2 := hA j (mem_of_mem_erase (mem_filter.mp hj).1)
    omega
  have e2 : (∏ j ∈ hi', (j - i)) ∣ (N + L - i).factorial := by
    have inj : Set.InjOn (fun j => j - i) (hi' : Set ℕ) := by
      intro a ha b hb hab
      have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2
      simp only at hab; omega
    rw [← Finset.prod_image (f := fun x => x) inj]
    apply key
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    have h1 := (mem_filter.mp hj).2
    have h3 := ne_of_mem_erase (mem_filter.mp hj).1
    have h2 := hA j (mem_of_mem_erase (mem_filter.mp hj).1)
    omega
  have e3 : (∏ j ∈ lo, (i - j)) * (∏ j ∈ hi', (j - i)) ∣ L.factorial := by
    refine (mul_dvd_mul e1 e2).trans ?_
    have := Nat.factorial_mul_factorial_dvd_factorial_add (i - N) (N + L - i)
    rwa [show i - N + (N + L - i) = L by omega] at this
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  have : (∏ j ∈ A.erase i, ((i : ℤ) - j)).natAbs = (∏ j ∈ lo, (i - j)) * (∏ j ∈ hi', (j - i)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (A.erase i) (· < i), Int.natAbs_mul,
      ← Int.natAbsHom_apply, ← Int.natAbsHom_apply, map_prod, map_prod]
    congr 1
    · refine prod_congr rfl fun j hj => ?_
      have := (mem_filter.mp hj).2
      simp only [Int.natAbsHom_apply]; omega
    · refine prod_congr rfl fun j hj => ?_
      have := (mem_filter.mp hj).2
      simp only [Int.natAbsHom_apply]; omega
  rw [this]; exact e3

/-- `L!` times the divided difference of `w` on `A` is an integer multiple of `d`. -/
theorem window_dvd (w : ℕ → ℤ) (d : ℤ) (A : Finset ℕ) (N L : ℕ)
    (hA : ∀ j ∈ A, N ≤ j ∧ j ≤ N + L) (hd : ∀ i ∈ A, d ∣ w i) :
    ∃ z : ℤ, (L.factorial : ℚ) * ∑ i ∈ A, (w i : ℚ) / ∏ j ∈ A.erase i, ((i : ℚ) - j) = d * z := by
  classical
  have h1 : ∀ i ∈ A, ∃ c : ℤ, (L.factorial : ℤ) = (∏ j ∈ A.erase i, ((i : ℤ) - j)) * c :=
    fun i hi => prod_dvd A N L i hA hi
  choose! c hc using h1
  choose! v hv using hd
  refine ⟨∑ i ∈ A, c i * v i, ?_⟩
  push_cast
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hne : (∏ j ∈ A.erase i, ((i : ℚ) - j)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
    exact_mod_cast (ne_of_mem_erase hj).symm
  have hq : (L.factorial : ℚ) = (∏ j ∈ A.erase i, ((i : ℚ) - j)) * c i := by exact_mod_cast hc i hi
  rw [hq, hv i hi]; push_cast; field_simp

#print axioms window_dvd
