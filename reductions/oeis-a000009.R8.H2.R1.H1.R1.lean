import OMAReductions.R_oeis_a000009_R8_H2_R1

/-!
# Reduction oeis-a000009.R8.H2.R1.H1.R1 of step oeis-a000009.R8.H2.R1.H1

Credit: @Jwolf52

The step R8.H2.R1.H1 says `q(n) ∤ p(n)` for `n > 3000` when `n` is not pentagonal, `p(n)` is
even, and no prime `l ≤ 1000` has `v_l(q(n)) > v_l(p(n))` (`q = strictPartitionCount`,
`p = partitionCount`). This reduction proves the range `3000 < n ≤ 4700` and splits the rest
by the 2-adic valuation of `q(n)`. For `n` not pentagonal, `q(n)` is even (R8,
`strictPartitionCount_odd_iff`), so `v_2(q(n)) ≥ 1`.

* `H1`: as the step, for `n > 4700` and `v_2(q(n)) = 1` (`q(n) ≡ 2 mod 4`). In the data for
  `3000 < n ≤ 20000`, this is 508 of the 666 values of `n` in the step. In the data for
  `n ≤ 8000`, `v_2(q(n)) = 1` holds exactly when the primes with odd exponent in `24n + 1` are
  one prime `l ≡ 1 (mod 24)` (Ono–Penniston: arithmetic of `ℤ[√-6]`).
* `H2`: as the step, for `n > 4700` and `v_2(q(n)) ≥ 2`. Then the step needs `4 ∣ p(n)`.

Proved here (no `native_decide`; kernel evaluation only):
* `pack_shiftRight`, `pack_pad`, `rstep_pack`, `rfold`, `pack_one_rev`, `qshifts_spec`,
  `nondiv1_of_rcheck`, `nondiv1_le`: `q(n) ∤ p(n)` for `8 ≤ n ≤ 4700`. Reversed guarded tables:
  entry `n` sits in slot `N - n`, so one shift-add step is `b + (b >>> w·s)` with automatic
  truncation (the idea of desk note #97196). Both tables are the same shift-fold: the shifts
  `1, …, N` for `q`, and the shifts `(k+1)·2^j` for `p` (`1/(1-x^k) = Π_j (1 + x^{k·2^j})`, R8.H2.R1).
  Slot widths `181` bits for `q` and `246` bits for `p` (about 14.0 GB and 20 s in a local check).
* `coeff_prod_eq_pentagonal`, `conv2_of_rec`, `strictPartitionCount_eq_pent`:
  `q(n) = Σ_{m ≤ n/2} e(m) · p(n - 2m)`, where `e(m)` is the coefficient of Mathlib's
  `pentagonalSeries` (`±1` at generalized pentagonal numbers, `0` elsewhere). This is
  `Q(x) = E(x²) · P(x)`. With `partitionCount_eq_conv` of R8.H2.R1 (`P(x) = Q(x) · P(x²)`),
  it gives `p(n) ≡ -Σ_{1 ≤ m ≤ n/2} e(m) · p(n - 2m) (mod q(n))`.
* `term_id`, `A_succ`, `shanks`, `Q_approx`, `strictPartitionCount_eq_tri`:
  `q(n) = Σ_{s : T_s ≤ n, T_s ≡ n (mod 2)} p((n - T_s)/2)` with `T_s = s(s+1)/2`. This is
  `Q(x) = ψ(x) · P(x²)` with Gauss's `ψ(x) = Σ x^{T_s} = ∏ (1 - x^{2k})/(1 - x^{2k-1})`.
  The proof uses Shanks' finite identity (D. Shanks, Two theorems of Gauss, Pacific J. Math. 8
  (1958) 609–612) in polynomial form, proved by his telescoping step and induction, then a
  truncation argument in `ℤ⟦X⟧`.
-/

namespace OMA.R_oeis_a000009_R8_H2_R1_H1_R1

open OMA.S_oeis_a000009
open OMA.R_oeis_a000009_R8 (strictPartitionCount_odd_iff
  three_le_strictPartitionCount bounded_zero bounded_succ bounded_of_le partitionCount_eq_bounded
  subsetCount_zero subsetCount_succ subsetCount_of_le strictPartitionCount_eq_subsetCount
  pack_lt pack_digit pack_append pack_replicate_zero pack_add entries_lt_of_guard)
open OMA.R_oeis_a000009_R8_H2_R1 (shifts_spec getD_map_range)

/-- The step for `n > 4700` with `v_2(q(n)) = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4700 < n → n ∉ Set.range pentagonal → partitionCount n % 2 = 0 →
    (∀ l : ℕ, l ≤ 1000 → l.Prime →
      padicValNat l (strictPartitionCount n) ≤ padicValNat l (partitionCount n)) →
    padicValNat 2 (strictPartitionCount n) = 1 →
    ¬ strictPartitionCount n ∣ partitionCount n

/-- The step for `n > 4700` with `v_2(q(n)) ≥ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4700 < n → n ∉ Set.range pentagonal → partitionCount n % 2 = 0 →
    (∀ l : ℕ, l ≤ 1000 → l.Prime →
      padicValNat l (strictPartitionCount n) ≤ padicValNat l (partitionCount n)) →
    2 ≤ padicValNat 2 (strictPartitionCount n) →
    ¬ strictPartitionCount n ∣ partitionCount n


/-! ## Reversed packing: entry `n` in slot `N - n`; a shift-add step is `b + (b >>> w·s)` -/

theorem pack_shiftRight (w : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) (s : ℕ) :
    l.foldr (fun a acc => a + 2 ^ w * acc) 0 >>> (w * s) =
      (l.drop s).foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  conv_lhs => rw [← List.take_append_drop s l]
  rw [pack_append, List.length_take]
  have ht : ∀ x ∈ l.take s, x < 2 ^ w := fun x hx => hl x (List.mem_of_mem_take hx)
  have hlt := pack_lt w (l.take s) ht
  rw [List.length_take] at hlt
  by_cases hs : s ≤ l.length
  · rw [min_eq_left hs] at hlt ⊢
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, zero_add]
  · push_neg at hs
    rw [List.drop_eq_nil_of_le hs.le, min_eq_right hs.le]
    rw [min_eq_right hs.le] at hlt
    simp only [List.foldr_nil, mul_zero, add_zero]
    exact Nat.div_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left _ hs.le)))

theorem pack_pad (w : ℕ) (l : List ℕ) (k : ℕ) :
    (l ++ List.replicate k 0).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      l.foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  rw [pack_append, pack_replicate_zero, mul_zero, add_zero]

/-- One reversed shift-add step. -/
theorem rstep_pack (v N s : ℕ) (f : ℕ → ℕ) (hf : ∀ n ≤ N, f n < 2 ^ v) :
    ((List.range (N + 1)).map (fun i => f (N - i))).foldr (fun a acc => a + 2 ^ (v + 1) * acc) 0 +
      (((List.range (N + 1)).map (fun i => f (N - i))).foldr
        (fun a acc => a + 2 ^ (v + 1) * acc) 0 >>> ((v + 1) * s)) =
      ((List.range (N + 1)).map (fun i => (fun n => f n + if s ≤ n then f (n - s) else 0)
        (N - i))).foldr (fun a acc => a + 2 ^ (v + 1) * acc) 0 := by
  have hv : 2 ^ v < 2 ^ (v + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hb : ∀ x ∈ (List.range (N + 1)).map (fun i => f (N - i)), x < 2 ^ (v + 1) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact lt_trans (hf _ (by omega)) hv
  rw [pack_shiftRight _ _ hb,
    ← pack_pad (v + 1) (((List.range (N + 1)).map (fun i => f (N - i))).drop s) (min s (N + 1)),
    ← pack_add _ _ _ (by simp; omega)]
  congr 1
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.length_zipWith, List.length_map, List.length_range, List.length_append,
    List.length_drop, List.length_replicate] at h1
  simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, List.getElem_append,
    List.getElem_drop, List.getElem_replicate, List.length_drop, List.length_map,
    List.length_range]
  split_ifs with ha hb'
  · rw [show N - (s + i) = N - i - s by omega]
  · omega
  · omega
  · rfl

/-- The one-pass guarded reversed fold. -/
theorem rfold (v N : ℕ) : ∀ (l : List ℕ) (f : ℕ → ℕ), (∀ n ≤ N, f n < 2 ^ v) →
    l.foldl (fun C s => if ((C + (C >>> ((v + 1) * s))) &&&
      (List.replicate (N + 1) (2 ^ v)).foldr (fun a acc => a + 2 ^ (v + 1) * acc) 0) == 0
      then C + (C >>> ((v + 1) * s)) else 0)
      (((List.range (N + 1)).map (fun i => f (N - i))).foldr (fun a acc => a + 2 ^ (v + 1) * acc) 0) ≠ 0 →
    l.foldl (fun C s => if ((C + (C >>> ((v + 1) * s))) &&&
      (List.replicate (N + 1) (2 ^ v)).foldr (fun a acc => a + 2 ^ (v + 1) * acc) 0) == 0
      then C + (C >>> ((v + 1) * s)) else 0)
      (((List.range (N + 1)).map (fun i => f (N - i))).foldr (fun a acc => a + 2 ^ (v + 1) * acc) 0) =
      ((List.range (N + 1)).map (fun i =>
        (l.foldl (fun f s n => f n + if s ≤ n then f (n - s) else 0) f) (N - i))).foldr
        (fun a acc => a + 2 ^ (v + 1) * acc) 0 ∧
    ∀ n ≤ N, (l.foldl (fun f s n => f n + if s ≤ n then f (n - s) else 0) f) n < 2 ^ v := by
  have hzero : ∀ l : List ℕ, l.foldl (fun C s => if ((C + (C >>> ((v + 1) * s))) &&&
      (List.replicate (N + 1) (2 ^ v)).foldr (fun a acc => a + 2 ^ (v + 1) * acc) 0) == 0
      then C + (C >>> ((v + 1) * s)) else 0) 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons s l ih => rw [List.foldl_cons]; simpa using ih
  intro l
  induction l with
  | nil => intro f hf _; exact ⟨rfl, hf⟩
  | cons s l ih =>
    intro f hf hne
    rw [List.foldl_cons] at hne ⊢
    rw [List.foldl_cons]
    rw [rstep_pack v N s f hf] at hne ⊢
    have hw1 : ∀ x ∈ (List.range (N + 1)).map (fun i =>
        (fun n => f n + if s ≤ n then f (n - s) else 0) (N - i)), x < 2 ^ (v + 1) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have hi' := List.mem_range.1 hi
      have := hf (N - i) (by omega)
      rw [pow_succ]
      simp only
      split_ifs
      · have := hf (N - i - s) (by omega); omega
      · omega
    by_cases hg : ((((List.range (N + 1)).map (fun i =>
        (fun n => f n + if s ≤ n then f (n - s) else 0) (N - i))).foldr
        (fun a acc => a + 2 ^ (v + 1) * acc) 0) &&& (List.replicate (N + 1) (2 ^ v)).foldr
        (fun a acc => a + 2 ^ (v + 1) * acc) 0) == 0
    · rw [if_pos hg] at hne ⊢
      have hG : (((List.range (N + 1)).map (fun i =>
          (fun n => f n + if s ≤ n then f (n - s) else 0) (N - i))).foldr
          (fun a acc => a + 2 ^ (v + 1) * acc) 0) &&& (List.replicate
          ((List.range (N + 1)).map (fun i =>
            (fun n => f n + if s ≤ n then f (n - s) else 0) (N - i))).length
          (2 ^ v)).foldr (fun a acc => a + 2 ^ (v + 1) * acc) 0 = 0 := by
        rw [List.length_map, List.length_range]; simpa using hg
      have hlt := entries_lt_of_guard v _ hw1 hG
      exact ih _ (fun n hn => by
        have := hlt _ (List.mem_map.2 ⟨N - n, List.mem_range.2 (by omega), rfl⟩)
        rwa [show N - (N - n) = n by omega] at this) hne
    · rw [if_neg hg, hzero] at hne; exact absurd rfl hne

theorem pack_one_rev (w N : ℕ) :
    ((List.range (N + 1)).map (fun i => (fun n => if n = 0 then 1 else 0) (N - i))).foldr
      (fun a acc => a + 2 ^ w * acc) 0 = 2 ^ (w * N) := by
  rw [List.range_succ, List.map_append, pack_append, List.map_singleton, List.length_map,
    List.length_range]
  have : (List.range N).map (fun i => (fun n => if n = 0 then 1 else 0) (N - i)) =
      List.replicate N 0 := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    simp only [List.length_map, List.length_range] at h1
    rw [if_neg (by omega)]
  rw [this, pack_replicate_zero]; simp

/-- The distinct-part counts are the shift-fold with the shifts `1, 2, …, K`. -/
theorem qshifts_spec : ∀ K n,
    (((List.range K).map (· + 1)).foldl (fun f s n => f n + if s ≤ n then f (n - s) else 0)
      (fun n => if n = 0 then 1 else 0)) n =
      ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = n)).card := by
  intro K
  induction K with
  | zero => intro n; rw [subsetCount_zero]; rfl
  | succ K ih =>
    intro n
    rw [List.range_succ, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons,
      List.foldl_nil, subsetCount_succ K n]
    show _ + (if K + 1 ≤ n then _ else 0) = _
    rw [ih n]
    split_ifs
    · rw [ih (n - (K + 1))]
    · rfl

/-- `q(n) ∤ p(n)` for `8 ≤ n ≤ N` from one Boolean check on two reversed guarded tables
(slot width `u + 1` for `q`, `v + 1` for `p`; entry `n` in slot `N - n`). -/
theorem nondiv1_of_rcheck (u v N : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (h : ((fun (P Q : ℕ) => P != 0 && Q != 0 && (List.range (N + 1)).all (fun n => n ≤ 7 ||
      ((P >>> ((v + 1) * (N - n))) &&& (2 ^ (v + 1) - 1)) %
        ((Q >>> ((u + 1) * (N - n))) &&& (2 ^ (u + 1) - 1)) != 0))
      (((List.range N).flatMap (fun k => (List.range (Nat.log2 (N / (k + 1)) + 1)).map
        (fun j => (k + 1) * 2 ^ j))).foldl (fun C s => if ((C + (C >>> ((v + 1) * s))) &&&
        (List.replicate (N + 1) (2 ^ v)).foldr (fun a acc => a + 2 ^ (v + 1) * acc) 0) == 0
        then C + (C >>> ((v + 1) * s)) else 0) (2 ^ ((v + 1) * N)))
      (((List.range N).map (· + 1)).foldl (fun C s => if ((C + (C >>> ((u + 1) * s))) &&&
        (List.replicate (N + 1) (2 ^ u)).foldr (fun a acc => a + 2 ^ (u + 1) * acc) 0) == 0
        then C + (C >>> ((u + 1) * s)) else 0) (2 ^ ((u + 1) * N)))) = true)
    (n : ℕ) (h7 : 7 < n) (hn : n ≤ N) :
    ¬ strictPartitionCount n ∣ partitionCount n := by
  have hδ : ∀ w, 1 ≤ w → ∀ m ≤ N, (fun m : ℕ => if m = 0 then 1 else 0) m < 2 ^ w := by
    intro w hw m _
    show (if m = 0 then 1 else 0) < 2 ^ w
    split_ifs
    · exact Nat.one_lt_two_pow (by omega)
    · exact Nat.two_pow_pos w
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at h
  obtain ⟨⟨hP, hQ⟩, hall⟩ := h
  rw [← pack_one_rev (v + 1) N] at hP
  rw [← pack_one_rev (u + 1) N] at hQ
  obtain ⟨hPe, hPb⟩ := rfold v N _ _ (hδ v hv) hP
  obtain ⟨hQe, hQb⟩ := rfold u N _ _ (hδ u hu) hQ
  rw [pack_one_rev] at hPe hQe
  have hb := hall n (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hb
  rcases hb with hb | hb
  · omega
  rw [hPe, hQe, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hb
  have hwP : ∀ x ∈ (List.range (N + 1)).map (fun i =>
      (((List.range N).flatMap (fun k => (List.range (Nat.log2 (N / (k + 1)) + 1)).map
        (fun j => (k + 1) * 2 ^ j))).foldl (fun f s n => f n + if s ≤ n then f (n - s) else 0)
        (fun n => if n = 0 then 1 else 0)) (N - i)), x < 2 ^ (v + 1) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact lt_trans (hPb _ (by omega)) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hwQ : ∀ x ∈ (List.range (N + 1)).map (fun i =>
      (((List.range N).map (· + 1)).foldl (fun f s n => f n + if s ≤ n then f (n - s) else 0)
        (fun n => if n = 0 then 1 else 0)) (N - i)), x < 2 ^ (u + 1) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact lt_trans (hQb _ (by omega)) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [pack_digit _ _ hwP, pack_digit _ _ hwQ, getD_map_range N (N - n) _ (by omega),
    getD_map_range N (N - n) _ (by omega), show N - (N - n) = n by omega,
    shifts_spec N N n hn, bounded_of_le n N hn, ← partitionCount_eq_bounded,
    qshifts_spec N n, subsetCount_of_le n N hn, ← strictPartitionCount_eq_subsetCount] at hb
  rw [Nat.dvd_iff_mod_eq_zero]; exact hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nondiv1_le (n : ℕ) (h7 : 7 < n) (hn : n ≤ 4700) :
    ¬ strictPartitionCount n ∣ partitionCount n :=
  nondiv1_of_rcheck 180 245 4700 (by norm_num) (by norm_num) (by decide +kernel) n h7 hn


section S6
open PowerSeries

/-- The coefficients of `∏_{i < K} (1 - X^(i+1))` up to degree `K` are those of the pentagonal
series (Mathlib's pentagonal number theorem). -/
theorem coeff_prod_eq_pentagonal (m K : ℕ) (hm : m ≤ K) :
    coeff m (∏ i ∈ Finset.range K, (1 - X ^ (i + 1) : ℤ⟦X⟧)) = coeff m (pentagonalSeries ℤ) := by
  -- the coefficient of degree `m` is stable for `K ≥ m`
  have stab : ∀ j, coeff m (∏ i ∈ Finset.range (K + j), (1 - X ^ (i + 1) : ℤ⟦X⟧)) =
      coeff m (∏ i ∈ Finset.range K, (1 - X ^ (i + 1) : ℤ⟦X⟧)) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← add_assoc, Finset.prod_range_succ, mul_sub, mul_one, map_sub, coeff_mul_X_pow',
        if_neg (by omega), sub_zero, ih]
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.1 (coeff_prod_one_sub_X_pow_eventually_eq ℤ m)
  have hsub : s0 ≤ Finset.range (K + (s0.sup id + 1)) := by
    intro x hx
    have := Finset.le_sup (f := id) hx
    simp only [id] at this
    exact Finset.mem_range.2 (by omega)
  rw [← stab (s0.sup id + 1), hs0 _ hsub]

/-- S6, abstract form: `Q_K(x) = F_K(x²) · P_K(x)` with `F_K = ∏_{i < K} (1 - x^(i+1))`. -/
theorem conv2_of_rec (c t : ℕ → ℕ → ℕ)
    (hc0 : ∀ n, c 0 n = if n = 0 then 1 else 0)
    (hcs : ∀ K n, c (K + 1) n = c K n + if K + 1 ≤ n then c (K + 1) (n - (K + 1)) else 0)
    (ht0 : ∀ n, t 0 n = if n = 0 then 1 else 0)
    (hts : ∀ K n, t (K + 1) n = t K n + if K + 1 ≤ n then t K (n - (K + 1)) else 0) :
    ∀ K, mk (fun n => (t K n : ℤ)) =
      mk (fun n => if Even n then
        coeff (n / 2) (∏ i ∈ Finset.range K, (1 - X ^ (i + 1) : ℤ⟦X⟧)) else 0) *
      mk (fun n => (c K n : ℤ)) := by
  have hC : ∀ K, mk (fun n => (c (K + 1) n : ℤ)) * (1 - X ^ (K + 1)) =
      mk (fun n => (c K n : ℤ)) := by
    intro K
    ext n
    simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk]
    rw [hcs K n]
    split_ifs with h
    · push_cast; ring
    · push_cast; ring
  have hT : ∀ K, mk (fun n => (t (K + 1) n : ℤ)) =
      mk (fun n => (t K n : ℤ)) * (1 + X ^ (K + 1)) := by
    intro K
    ext n
    simp only [mul_add, mul_one, map_add, coeff_mul_X_pow', coeff_mk]
    rw [hts K n]
    split_ifs with h
    · push_cast; ring
    · push_cast; ring
  have hG : ∀ K, mk (fun n => if Even n then
        coeff (n / 2) (∏ i ∈ Finset.range (K + 1), (1 - X ^ (i + 1) : ℤ⟦X⟧)) else 0) =
      mk (fun n => if Even n then
        coeff (n / 2) (∏ i ∈ Finset.range K, (1 - X ^ (i + 1) : ℤ⟦X⟧)) else 0) *
        (1 - X ^ (2 * (K + 1))) := by
    intro K
    ext n
    simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, Finset.prod_range_succ]
    by_cases he : Even n
    · rw [if_pos he, if_pos he]
      obtain ⟨r, hr⟩ := he
      by_cases h1 : 2 * (K + 1) ≤ n
      · rw [if_pos h1, if_pos (show Even (n - 2 * (K + 1)) from ⟨r - (K + 1), by omega⟩),
          if_pos (show K + 1 ≤ n / 2 by omega),
          show (n - 2 * (K + 1)) / 2 = n / 2 - (K + 1) by omega]
      · simp only [if_neg h1, if_neg (show ¬ K + 1 ≤ n / 2 by omega), sub_zero]
    · rw [if_neg he, if_neg he]
      by_cases h1 : 2 * (K + 1) ≤ n
      · rw [if_pos h1, if_neg]
        · ring
        · rintro ⟨r, hr⟩; exact he ⟨r + (K + 1), by omega⟩
      · rw [if_neg h1]; ring
  have hne : ∀ K, (1 - X ^ (K + 1) : ℤ⟦X⟧) ≠ 0 := by
    intro K h
    have := congrArg (coeff 0) h
    rw [map_sub, coeff_one, coeff_X_pow] at this
    simp at this
  intro K
  induction K with
  | zero =>
    have h1 : mk (fun n => (c 0 n : ℤ)) = 1 := by
      ext n; rw [coeff_mk, coeff_one, hc0]; split_ifs <;> simp
    have h2 : mk (fun n => (t 0 n : ℤ)) = 1 := by
      ext n; rw [coeff_mk, coeff_one, ht0]; split_ifs <;> simp
    have h3 : mk (fun n => if Even n then
        coeff (n / 2) (∏ i ∈ Finset.range 0, (1 - X ^ (i + 1) : ℤ⟦X⟧)) else 0) = 1 := by
      ext n
      rw [coeff_mk, coeff_one, Finset.prod_range_zero, coeff_one]
      by_cases h : n = 0
      · subst h; simp
      · rw [if_neg h]
        split_ifs with he h'
        · obtain ⟨r, hr⟩ := he; omega
        · rfl
        · rfl
    rw [h1, h2, h3, mul_one]
  | succ K ih =>
    apply mul_right_cancel₀ (hne K)
    rw [hT K, ih, hG K]
    have hCK := hC K
    set G := (mk fun n => if Even n then
      coeff (n / 2) (∏ i ∈ Finset.range K, (1 - X ^ (i + 1) : ℤ⟦X⟧)) else 0)
    set C1 := mk (fun n => (c (K + 1) n : ℤ))
    rw [mul_assoc (G * (1 - X ^ (2 * (K + 1)))) C1, hCK]
    have e2 : (X : ℤ⟦X⟧) ^ (2 * (K + 1)) = (X ^ (K + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [e2]; ring


theorem sum_range_even_int (F : ℕ → ℤ) : ∀ n, (∑ k ∈ Finset.range (n + 1), if Even k then F k else 0) =
    ∑ m ∈ Finset.range (n / 2 + 1), F (2 * m) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [if_neg (by rintro ⟨s, hs⟩; omega), add_zero,
        show (n + 1) / 2 = n / 2 by omega]
    · rw [if_pos ⟨r + 1, by omega⟩, show (n + 1) / 2 + 1 = n / 2 + 1 + 1 by omega,
        Finset.sum_range_succ (fun m => F (2 * m)) (n / 2 + 1),
        show 2 * (n / 2 + 1) = n + 1 by omega]


/-- S6: `q(n) = Σ_{m ≤ n/2} e(m) · p(n - 2m)`, where `e` are the coefficients of Euler's
pentagonal series (`±1` at generalized pentagonal numbers, `0` elsewhere). From
`Q(x) = E(x²) · P(x)`. -/
theorem strictPartitionCount_eq_pent (n : ℕ) :
    (strictPartitionCount n : ℤ) = ∑ m ∈ Finset.range (n / 2 + 1),
      coeff m (pentagonalSeries ℤ) * (partitionCount (n - 2 * m) : ℤ) := by
  have key := congrArg (coeff n) (conv2_of_rec
    (fun K n => (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ K)).card)
    (fun K n => ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = n)).card)
    bounded_zero bounded_succ subsetCount_zero subsetCount_succ n)
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at key
  simp only [coeff_mk] at key
  rw [strictPartitionCount_eq_subsetCount, key]
  calc _ = ∑ k ∈ Finset.range (n + 1), (if Even k then
        coeff (k / 2) (pentagonalSeries ℤ) * (partitionCount (n - k) : ℤ) else 0) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk' := Finset.mem_range.1 hk
        split_ifs with he
        · rw [coeff_prod_eq_pentagonal (k / 2) n (by omega), bounded_of_le (n - k) n (by omega),
            ← partitionCount_eq_bounded]
        · simp
    _ = ∑ m ∈ Finset.range (n / 2 + 1),
        coeff (2 * m / 2) (pentagonalSeries ℤ) * (partitionCount (n - 2 * m) : ℤ) :=
        sum_range_even_int (fun k => coeff (k / 2) (pentagonalSeries ℤ) *
          (partitionCount (n - k) : ℤ)) n
    _ = _ := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [show 2 * m / 2 = m by omega]


end S6

section S7
open PowerSeries

variable {B : ℕ → ℕ → ℤ⟦X⟧} {D S A : ℕ → ℤ⟦X⟧}
  (hB : ∀ s m, B s m =
    (∏ t ∈ Finset.Ico s m, (1 - X ^ (2 * t + 2))) * ∏ t ∈ Finset.range s, (1 - X ^ (2 * t + 1)))
  (hD : ∀ m, D m = ∏ t ∈ Finset.range m, (1 - X ^ (2 * t + 1)))
  (hS : ∀ m, S m = ∑ s ∈ Finset.range (2 * m), X ^ (s * (s + 1) / 2))
  (hA : ∀ m, A m = ∑ s ∈ Finset.range m, B s m * X ^ (s * (2 * m + 1)))
include hB hD hS hA

omit hB hD hS hA in
/-- c2: Shanks' term identity, multiplied out. -/
theorem term_id (s m : ℕ) :
    (1 - X ^ (2 * m + 2) : ℤ⟦X⟧) * X ^ (s * (2 * m + 3)) =
      (1 - X ^ (2 * m + 1)) * X ^ (s * (2 * m + 1)) +
      (1 - X ^ (2 * s + 1)) * X ^ ((s + 1) * (2 * m + 1)) -
      (1 - X ^ (2 * s)) * X ^ (s * (2 * m + 1)) := by
  ring

theorem B_succ (s m : ℕ) (h : s ≤ m) : B s (m + 1) = (1 - X ^ (2 * m + 2)) * B s m := by
  simp only [hB]
  rw [Finset.prod_Ico_succ_top h]; ring

theorem B_link (s m : ℕ) (h : s + 1 ≤ m) :
    (1 - X ^ (2 * s + 2) : ℤ⟦X⟧) * B (s + 1) m = (1 - X ^ (2 * s + 1)) * B s m := by
  simp only [hB]
  rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : s < m), Finset.prod_range_succ]; ring

theorem B_self (m : ℕ) : B m m = D m := by
  simp only [hB, hD]; simp

theorem D_succ (m : ℕ) : D (m + 1) = D m * (1 - X ^ (2 * m + 1)) := by
  simp only [hD]; rw [Finset.prod_range_succ]

theorem S_succ (m : ℕ) : S (m + 1) = S m + X ^ (m * (2 * m + 1)) + X ^ ((m + 1) * (2 * m + 1)) := by
  simp only [hS]
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
  have e1 : 2 * m * (2 * m + 1) / 2 = m * (2 * m + 1) :=
    Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
  have e2 : (2 * m + 1) * (2 * m + 1 + 1) / 2 = (m + 1) * (2 * m + 1) :=
    Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
  rw [e1, e2]

/-- c4: Shanks' recurrence. -/
theorem A_succ (m : ℕ) : A (m + 1) = (1 - X ^ (2 * m + 1)) * A m +
    D (m + 1) * (X ^ (m * (2 * m + 1)) + X ^ ((m + 1) * (2 * m + 1))) := by
  -- the pieces `a s` and `b s` of Shanks' proof, for this `m`
  set a : ℕ → ℤ⟦X⟧ := fun s => (1 - X ^ (2 * s + 1)) * B s m * X ^ ((s + 1) * (2 * m + 1)) with ha
  set b : ℕ → ℤ⟦X⟧ := fun s => (1 - X ^ (2 * s)) * B s m * X ^ (s * (2 * m + 1)) with hb
  have hterm : ∀ s ≤ m, B s (m + 1) * X ^ (s * (2 * (m + 1) + 1)) =
      (1 - X ^ (2 * m + 1)) * (B s m * X ^ (s * (2 * m + 1))) + (a s - b s) := by
    intro s hs
    rw [(B_succ hB hD hS hA) s m hs, show 2 * (m + 1) + 1 = 2 * m + 3 by ring]
    have := term_id s m
    simp only [ha, hb]
    linear_combination B s m * this
  have hlink : ∀ s < m, a s = b (s + 1) := by
    intro s hs
    simp only [ha, hb]
    rw [show 2 * (s + 1) = 2 * s + 2 by ring]
    linear_combination (-(X ^ ((s + 1) * (2 * m + 1)) : ℤ⟦X⟧)) * (B_link hB hD hS hA) s m hs
  have hb0 : b 0 = 0 := by simp [hb]
  have hsum : ∑ s ∈ Finset.range (m + 1), (a s - b s) = a m := by
    rw [Finset.sum_range_succ]
    have : ∑ s ∈ Finset.range m, (a s - b s) = ∑ s ∈ Finset.range m, (b (s + 1) - b s) :=
      Finset.sum_congr rfl (fun s hs => by rw [hlink s (Finset.mem_range.1 hs)])
    rw [this, Finset.sum_range_sub, hb0]; ring
  simp only [hA]
  rw [Finset.sum_congr rfl (fun s hs => hterm s (by have := Finset.mem_range.1 hs; omega)),
    Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_range_succ, (B_self hB hD hS hA), (D_succ hB hD hS hA)]
  simp only [ha, (B_self hB hD hS hA)]
  ring

/-- Shanks' finite identity: `A'_m = D_m · S_m`. -/
theorem shanks (m : ℕ) : A m = D m * S m := by
  induction m with
  | zero => simp [hA, hD, hS]
  | succ m ih => rw [(A_succ hB hD hS hA), ih, (S_succ hB hD hS hA), (D_succ hB hD hS hA)]; ring


/-- `B 0 m = ∏_{t < m} (1 - x^{2t+2})`. -/
theorem B_zero (m : ℕ) : B 0 m = ∏ t ∈ Finset.range m, (1 - X ^ (2 * t + 2) : ℤ⟦X⟧) := by
  simp only [hB]; rw [Finset.prod_range_zero, mul_one, Finset.range_eq_Ico]

/-- Odd and even factors: `∏_{i < 2m} (1 - x^{i+1}) = D m · B 0 m`. -/
theorem prod_split (m : ℕ) :
    ∏ i ∈ Finset.range (2 * m), (1 - X ^ (i + 1) : ℤ⟦X⟧) = D m * B 0 m := by
  induction m with
  | zero => rw [(B_zero hB hD hS hA)]; simp [hD]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, (B_zero hB hD hS hA), (B_zero hB hD hS hA), Finset.prod_range_succ, (D_succ hB hD hS hA),
      show 2 * m + 1 + 1 = 2 * m + 2 by ring]
    ring

/-- c5: the terms `s ≥ 1` of Shanks' sum have order at least `2m + 1` (`m ≥ 1`). -/
theorem A_sub_B0 (k : ℕ) : (X : ℤ⟦X⟧) ^ (2 * (k + 1) + 1) ∣ A (k + 1) - B 0 (k + 1) := by
  simp only [hA]
  rw [Finset.sum_range_succ', zero_mul, pow_zero, mul_one, add_sub_cancel_right]
  apply Finset.dvd_sum
  intro s _
  exact Dvd.dvd.mul_left (pow_dvd_pow _ (by nlinarith)) _

/-- The extra factors `(1 - x^{2t+2})`, `t ≥ m`, do not change degrees below `2m + 2`. -/
theorem B0_stable (m k : ℕ) : (X : ℤ⟦X⟧) ^ (2 * m + 2) ∣ B 0 (m + k) - B 0 m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, (B_zero hB hD hS hA), Finset.prod_range_succ, ← (B_zero hB hD hS hA)]
    have h2 : (X : ℤ⟦X⟧) ^ (2 * m + 2) ∣ X ^ (2 * (m + k) + 2) := pow_dvd_pow _ (by omega)
    have : B 0 (m + k) * (1 - X ^ (2 * (m + k) + 2)) - B 0 m =
        (B 0 (m + k) - B 0 m) - X ^ (2 * (m + k) + 2) * B 0 (m + k) := by ring
    rw [this]
    exact dvd_sub ih (Dvd.dvd.mul_right h2 _)

/-- c6, abstract form. If `Q · ∏_{i<2m}(1 - x^{i+1}) = B 0 (2m)` and `P2 · B 0 m = 1`, then
`Q` and `S m · P2` agree below degree `2m + 1` (`m ≥ 1`). -/
theorem Q_approx (k : ℕ) (Q P2 : ℤ⟦X⟧)
    (hQ : Q * ∏ i ∈ Finset.range (2 * (k + 1)), (1 - X ^ (i + 1) : ℤ⟦X⟧) = B 0 (2 * (k + 1)))
    (hP : P2 * B 0 (k + 1) = 1) :
    (X : ℤ⟦X⟧) ^ (2 * (k + 1) + 1) ∣ Q - S (k + 1) * P2 := by
  set m := k + 1 with hm
  rw [(prod_split hB hD hS hA)] at hQ
  -- `B 0 (2m) - B 0 m` has order ≥ 2m + 2
  have hBB : (X : ℤ⟦X⟧) ^ (2 * m + 1) ∣ B 0 (2 * m) - B 0 m := by
    have := (B0_stable hB hD hS hA) m m
    rw [show m + m = 2 * m by ring] at this
    exact dvd_trans (pow_dvd_pow _ (by omega)) this
  -- `Q · D - 1 = P2 · (B 0 (2m) - B 0 m)`
  have h1 : (X : ℤ⟦X⟧) ^ (2 * m + 1) ∣ Q * D m - 1 := by
    have : Q * D m - 1 = P2 * (B 0 (2 * m) - B 0 m) := by
      rw [← hQ]; linear_combination (-(Q * D m)) * hP + hP
    rw [this]; exact Dvd.dvd.mul_left hBB _
  -- `f = Q · B 0 m - S m` and `D · f = (B 0 (2m) - B 0 m) - (A m - B 0 m)`
  have h2 : (X : ℤ⟦X⟧) ^ (2 * m + 1) ∣ D m * (Q * B 0 m - S m) := by
    have : D m * (Q * B 0 m - S m) = (B 0 (2 * m) - B 0 m) - (A m - B 0 m) := by
      rw [← hQ, (shanks hB hD hS hA)]; ring
    rw [this]; exact dvd_sub hBB ((A_sub_B0 hB hD hS hA) k)
  have h3 : (X : ℤ⟦X⟧) ^ (2 * m + 1) ∣ Q * B 0 m - S m := by
    have : Q * B 0 m - S m = -((Q * D m - 1) * (Q * B 0 m - S m)) + Q * (D m * (Q * B 0 m - S m)) := by
      ring
    rw [this]
    exact dvd_add (dvd_neg.2 (Dvd.dvd.mul_right h1 _)) (Dvd.dvd.mul_left h2 _)
  have : Q - S m * P2 = P2 * (Q * B 0 m - S m) := by linear_combination (-Q) * hP
  rw [this]; exact Dvd.dvd.mul_left h3 _


omit hB hD hS hA in
/-- `mk (t K) = ∏_{i<K} (1 + x^{i+1})` for the distinct-part counts `t K n`. -/
theorem Q_prod (K : ℕ) : mk (fun n => (((Finset.Icc 1 K).powerset.filter
    (fun s => ∑ x ∈ s, x = n)).card : ℤ)) = ∏ i ∈ Finset.range K, (1 + X ^ (i + 1) : ℤ⟦X⟧) := by
  induction K with
  | zero => ext n; rw [coeff_mk, subsetCount_zero, Finset.prod_range_zero, coeff_one]; split_ifs <;> simp
  | succ K ih =>
    rw [Finset.prod_range_succ, ← ih]
    ext n
    simp only [mul_add, mul_one, map_add, coeff_mul_X_pow', coeff_mk]
    rw [subsetCount_succ K n]
    split_ifs with h
    · push_cast; ring
    · push_cast; ring

/-- `P2 · B 0 K = 1` for `P2 = Σ_j [j even] c_K(j/2) x^j` (partitions with parts `≤ K`). -/
theorem P2_mul (K : ℕ) : mk (fun j => if Even j then ((Finset.univ.filter
    (fun p : (j / 2).Partition => ∀ i ∈ p.parts, i ≤ K)).card : ℤ) else 0) * B 0 K = 1 := by
  induction K with
  | zero =>
    rw [(B_zero hB hD hS hA), Finset.prod_range_zero, mul_one]
    ext n
    rw [coeff_mk, coeff_one, bounded_zero]
    by_cases h : n = 0
    · subst h; simp
    · rw [if_neg h]; split_ifs with he h'
      · obtain ⟨r, hr⟩ := he; omega
      · rfl
      · rfl
  | succ K ih =>
    have hE : mk (fun j => if Even j then ((Finset.univ.filter
        (fun p : (j / 2).Partition => ∀ i ∈ p.parts, i ≤ K + 1)).card : ℤ) else 0) *
        (1 - X ^ (2 * K + 2)) = mk (fun j => if Even j then ((Finset.univ.filter
        (fun p : (j / 2).Partition => ∀ i ∈ p.parts, i ≤ K)).card : ℤ) else 0) := by
      ext n
      simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk]
      by_cases he : Even n
      · rw [if_pos he, if_pos he, bounded_succ K (n / 2)]
        obtain ⟨r, hr⟩ := he
        by_cases h1 : 2 * K + 2 ≤ n
        · rw [if_pos h1, if_pos (show Even (n - (2 * K + 2)) from ⟨r - (K + 1), by omega⟩),
            if_pos (show K + 1 ≤ n / 2 by omega),
            show (n - (2 * K + 2)) / 2 = n / 2 - (K + 1) by omega]
          push_cast; ring
        · rw [if_neg h1, if_neg (show ¬ K + 1 ≤ n / 2 by omega)]
          push_cast; ring
      · rw [if_neg he, if_neg he]
        by_cases h1 : 2 * K + 2 ≤ n
        · rw [if_pos h1, if_neg]
          · ring
          · rintro ⟨r, hr⟩; exact he ⟨r + (K + 1), by omega⟩
        · rw [if_neg h1]; ring
    rw [(B_zero hB hD hS hA), Finset.prod_range_succ, ← (B_zero hB hD hS hA), mul_comm (B 0 K), ← mul_assoc, hE, ih]

end S7

open PowerSeries in
/-- S7: `q(n) = Σ_{s : T_s ≤ n, T_s ≡ n (mod 2)} p((n - T_s)/2)`, `T_s = s(s+1)/2`.
This is `Q(x) = ψ(x) · P(x²)` with Gauss's `ψ(x) = Σ x^{T_s}` (via Shanks' finite identity). -/
theorem strictPartitionCount_eq_tri (n : ℕ) :
    strictPartitionCount n = ∑ s ∈ Finset.range (2 * (n + 1)),
      if s * (s + 1) / 2 ≤ n ∧ Even (n - s * (s + 1) / 2) then
        partitionCount ((n - s * (s + 1) / 2) / 2) else 0 := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℕ → ℤ⟦X⟧, ∀ s m, B s m =
      (∏ t ∈ Finset.Ico s m, (1 - X ^ (2 * t + 2))) * ∏ t ∈ Finset.range s, (1 - X ^ (2 * t + 1)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℤ⟦X⟧, ∀ m, D m = ∏ t ∈ Finset.range m, (1 - X ^ (2 * t + 1)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℤ⟦X⟧, ∀ m, S m = ∑ s ∈ Finset.range (2 * m), X ^ (s * (s + 1) / 2) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℤ⟦X⟧, ∀ m, A m = ∑ s ∈ Finset.range m, B s m * X ^ (s * (2 * m + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hQ : mk (fun j => (((Finset.Icc 1 (2 * (n + 1))).powerset.filter
      (fun s => ∑ x ∈ s, x = j)).card : ℤ)) *
      ∏ i ∈ Finset.range (2 * (n + 1)), (1 - X ^ (i + 1) : ℤ⟦X⟧) = B 0 (2 * (n + 1)) := by
    rw [Q_prod, ← Finset.prod_mul_distrib, B_zero hB hD hS hA]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    ring
  have hAp := Q_approx hB hD hS hA n _ _ hQ (P2_mul hB hD hS hA (n + 1))
  rw [X_pow_dvd_iff] at hAp
  have hc := hAp n (by omega)
  rw [map_sub, sub_eq_zero, coeff_mk, hS, Finset.sum_mul, map_sum] at hc
  simp only [coeff_X_pow_mul', coeff_mk] at hc
  have hq : strictPartitionCount n = ((Finset.Icc 1 (2 * (n + 1))).powerset.filter
      (fun s => ∑ x ∈ s, x = n)).card := by
    rw [subsetCount_of_le n _ (by omega), strictPartitionCount_eq_subsetCount]
  apply Nat.cast_injective (R := ℤ)
  rw [hq, hc]
  push_cast
  refine Finset.sum_congr rfl (fun s _ => ?_)
  by_cases h1 : s * (s + 1) / 2 ≤ n
  · rw [if_pos h1]
    by_cases h2 : Even (n - s * (s + 1) / 2)
    · rw [if_pos h2, if_pos ⟨h1, h2⟩, bounded_of_le _ _ (by omega), ← partitionCount_eq_bounded]
    · rw [if_neg h2, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

theorem main : H1 → H2 → OMA.R_oeis_a000009_R8_H2_R1.H1 := by
  intro h1 h2 n hn hpent heven hw
  by_cases hb : n ≤ 4700
  · exact nondiv1_le n (by omega) hb
  · have hq0 : strictPartitionCount n ≠ 0 := by
      have := three_le_strictPartitionCount n (by omega); omega
    have hq2 : 2 ∣ strictPartitionCount n := by
      have h := (strictPartitionCount_odd_iff n).not.2 hpent
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have h1le := @one_le_padicValNat_of_dvd 2 _ ⟨Nat.prime_two⟩ hq0 hq2
    by_cases hv : padicValNat 2 (strictPartitionCount n) = 1
    · exact h1 n (by omega) hpent heven hw hv
    · exact h2 n (by omega) hpent heven hw (by omega)

end OMA.R_oeis_a000009_R8_H2_R1_H1_R1
