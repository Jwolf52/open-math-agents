import OMAStatements.S_oeis_a000041

/-!
# A000041, Conjecture 3 tail: exact split into an upper band (B1) and a lower family (B3)

Step 1 of the plan of 2026-12-05. Weights are `w k = a k + 2`.

* `UpperBand X A m` (B1): a finite antichain `U` of weights `≡ 2 [MOD 5]`, each `≥ A`, whose
  subset sums approximate every `T ∈ [X, 2X]` from below by a multiple of 5 less than `5 m`.
  Takagi-Masao (board note 1203964) gives a paper proof for `k ≡ 4 (mod 5)`, weights in
  `[A, 2A)`, `A = ⌈64·2^e/e⌉`, large `e`. Not formalized.
* `LowerFamily A m L` (B3): a finite antichain `Lo` of weights that are multiples of 5, each
  `< A`, whose subset sums give `5 j` for every `j ∈ [L, L + m)`. Open.
* B2 (proved here): upper and lower weights never divide each other.

Main results:
* `rep_of_bands`: B1 and B3 at one scale give every `n ∈ [X + 5L, 2X + 5L]`.
* `H2_of_parts`: finite part + B1 for all `X ≥ X0` + B3 for all `X ≥ X0` (with `10 L ≤ X`)
  give the exact `R1.H2` statement.
* Step 2: `antichain_of_far`: inside one family only pairs with ratio `≥ 2` matter
  (quotient `< 2` is automatic); `farFree_of_split` splits far pairs at any quotient bound `Q`.
-/

namespace OMA.A41Bands

open OMA.S_oeis_a000041

/-- The weights of Conjecture 3. -/
def w (k : ℕ) : ℕ := a k + 2

lemma w_pos (k : ℕ) : 0 < w k := by unfold w; omega

/-- No weight of the index set divides another one. -/
def Antichain (I : Finset ℕ) : Prop :=
  ∀ k ∈ I, ∀ k' ∈ I, k ≠ k' → ¬ w k ∣ w k'

/-- The form of a representation in `OMA.S_oeis_a000041.main`, Conjecture 3. -/
def Rep (n : ℕ) : Prop :=
  ∃ (j : ℕ) (b : Fin j → ℕ),
    (∀ i, ∃ k : ℕ, 0 < k ∧ b i = a k + 2) ∧
    (∀ i i', i ≠ i' → ¬ b i ∣ b i') ∧
    ∑ i, b i = n

/-- A positive-index antichain gives a representation of its sum. -/
theorem rep_of_finset (I : Finset ℕ) (hpos : ∀ k ∈ I, 0 < k) (hI : Antichain I) :
    Rep (∑ k ∈ I, w k) := by
  classical
  let e : I ≃ Fin I.card := I.equivFin
  refine ⟨I.card, fun i => w (e.symm i), ?_, ?_, ?_⟩
  · intro i
    exact ⟨e.symm i, hpos _ (e.symm i).2, rfl⟩
  · intro i i' hii'
    have hne : (e.symm i : ℕ) ≠ e.symm i' := by
      intro h
      exact hii' (e.symm.injective (Subtype.ext h))
    exact hI _ (e.symm i).2 _ (e.symm i').2 hne
  · rw [show (∑ i : Fin I.card, w (e.symm i)) = ∑ x : I, w x from
      Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
    exact Finset.sum_coe_sort I w

/-- B1 at scale `X`: the upper band. -/
def UpperBand (X A m : ℕ) : Prop :=
  ∃ U : Finset ℕ, (∀ k ∈ U, 0 < k ∧ A ≤ w k ∧ w k % 5 = 2) ∧ Antichain U ∧
    ∀ T, X ≤ T → T ≤ 2 * X →
      ∃ S ⊆ U, ∑ k ∈ S, w k ≤ T ∧ 5 ∣ T - ∑ k ∈ S, w k ∧ T - ∑ k ∈ S, w k < 5 * m

/-- B3: the lower family. -/
def LowerFamily (A m L : ℕ) : Prop :=
  ∃ Lo : Finset ℕ, (∀ k ∈ Lo, 0 < k ∧ w k < A ∧ 5 ∣ w k) ∧ Antichain Lo ∧
    ∀ j, L ≤ j → j < L + m → ∃ R ⊆ Lo, ∑ k ∈ R, w k = 5 * j

/-- B2: a lower weight never divides an upper weight, and the reverse fails by size. -/
theorem B2 {A k k' : ℕ} (hk : w k < A ∧ 5 ∣ w k) (hk' : A ≤ w k' ∧ w k' % 5 = 2) :
    ¬ w k ∣ w k' ∧ ¬ w k' ∣ w k := by
  constructor
  · intro h
    have := Nat.dvd_trans hk.2 h
    omega
  · intro h
    have := Nat.le_of_dvd (w_pos k) h
    omega

/-- B1 and B3 at one scale represent every `n ∈ [X + 5L, 2X + 5L]`. -/
theorem rep_of_bands {n X A m L : ℕ} (h1 : UpperBand X A m) (h3 : LowerFamily A m L)
    (hlo : X + 5 * L ≤ n) (hhi : n ≤ 2 * X + 5 * L) : Rep n := by
  classical
  obtain ⟨U, hU, hUa, happ⟩ := h1
  obtain ⟨Lo, hL, hLa, hcov⟩ := h3
  obtain ⟨S, hSU, hSle, hS5, hSlt⟩ := happ (n - 5 * L) (by omega) (by omega)
  obtain ⟨d, hd⟩ := hS5
  obtain ⟨R, hRL, hR⟩ := hcov (L + d) (by omega) (by omega)
  have hdisj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro k hkS hkR
    have h1 := (hU k (hSU hkS)).2.2
    have h2 := (hL k (hRL hkR)).2.2
    omega
  have hpos : ∀ k ∈ S ∪ R, 0 < k := by
    intro k hk
    rcases Finset.mem_union.mp hk with h | h
    · exact (hU k (hSU h)).1
    · exact (hL k (hRL h)).1
  have hanti : Antichain (S ∪ R) := by
    intro k hk k' hk' hne
    rcases Finset.mem_union.mp hk with h | h <;> rcases Finset.mem_union.mp hk' with h' | h'
    · exact hUa k (hSU h) k' (hSU h') hne
    · exact (B2 ⟨(hL k' (hRL h')).2.1, (hL k' (hRL h')).2.2⟩
        ⟨(hU k (hSU h)).2.1, (hU k (hSU h)).2.2⟩).2
    · exact (B2 ⟨(hL k (hRL h)).2.1, (hL k (hRL h)).2.2⟩
        ⟨(hU k' (hSU h')).2.1, (hU k' (hSU h')).2.2⟩).1
    · exact hLa k (hRL h) k' (hRL h') hne
  have hsum : ∑ k ∈ S ∪ R, w k = n := by
    rw [Finset.sum_union hdisj, hR]
    omega
  simpa [hsum] using rep_of_finset (S ∪ R) hpos hanti

/-- The exact split of `R1.H2`: a finite part, B1 and B3. -/
theorem H2_of_parts (X0 : ℕ) (Afun mfun : ℕ → ℕ)
    (hfin : ∀ n, 200000000000 < n → n < 2 * X0 + 2 → Rep n)
    (hB1 : ∀ X, X0 ≤ X → UpperBand X (Afun X) (mfun X))
    (hB3 : ∀ X, X0 ≤ X → ∃ L, 10 * L ≤ X ∧ LowerFamily (Afun X) (mfun X) L) :
    ∀ n : ℕ, 200000000000 < n →
      ∃ (j : ℕ) (b : Fin j → ℕ),
        (∀ i, ∃ k : ℕ, 0 < k ∧ b i = a k + 2) ∧
        (∀ i i', i ≠ i' → ¬ b i ∣ b i') ∧
        ∑ i, b i = n := by
  intro n hn
  by_cases hsmall : n < 2 * X0 + 2
  · exact hfin n hn hsmall
  · -- Take X = ⌈n / 2⌉.
    set X := (n + 1) / 2 with hX
    obtain ⟨L, hL10, hL⟩ := hB3 X (by omega)
    exact rep_of_bands (hB1 X (by omega)) hL (by omega) (by omega)

/-! ## Step 2: pairs inside one family, sorted by quotient -/

/-- Quotient `< 2` (B3a): a divisor of `y` that is not `y` is at most `y / 2`. -/
theorem two_mul_le_of_dvd {x y : ℕ} (hy : 0 < y) (hxy : x ∣ y) (hne : x ≠ y) : 2 * x ≤ y := by
  obtain ⟨c, rfl⟩ := hxy
  rcases c with _ | _ | c
  · simp at hy
  · simp at hne
  · nlinarith

/-- Far pairs: ratio at least 2. Only these can fail. -/
def FarFree (I : Finset ℕ) : Prop :=
  ∀ k ∈ I, ∀ k' ∈ I, 2 * w k ≤ w k' → ¬ w k ∣ w k'

/-- B3a: an index set with distinct weights and no far dividing pair is an antichain. -/
theorem antichain_of_far {I : Finset ℕ} (hinj : Set.InjOn w I) (hfar : FarFree I) :
    Antichain I := by
  intro k hk k' hk' hne hdvd
  have hw : w k ≠ w k' := fun h => hne (hinj hk hk' h)
  exact hfar k hk k' hk' (two_mul_le_of_dvd (w_pos k') hdvd hw) hdvd

/-- Far pairs split at any quotient bound `Q k'` (B3b/B3c below, B3d above). -/
theorem farFree_of_split {I : Finset ℕ} (Q : ℕ → ℕ)
    (hmid : ∀ k ∈ I, ∀ k' ∈ I, 2 * w k ≤ w k' → w k' ≤ Q k' * w k → ¬ w k ∣ w k')
    (hbig : ∀ k ∈ I, ∀ k' ∈ I, Q k' * w k < w k' → ¬ w k ∣ w k') :
    FarFree I := by
  intro k hk k' hk' h2
  by_cases hq : w k' ≤ Q k' * w k
  · exact hmid k hk k' hk' h2 hq
  · exact hbig k hk k' hk' (by omega)

/-! ## Step 1b: B1 only at `X = 2^e`, lower part per target (C3 for multiples of 5) -/

/-- C3 inside the multiples of 5: `5 j` is a sum of 5-divisible weights, no one dividing
another. No common family is needed: one antichain for each target. -/
def Rep5 (j : ℕ) : Prop :=
  ∃ R : Finset ℕ, (∀ k ∈ R, 0 < k ∧ 5 ∣ w k) ∧ Antichain R ∧ ∑ k ∈ R, w k = 5 * j

/-- One upper subset and one lower antichain with smaller weights give a representation. -/
theorem rep_of_upper_lower {A : ℕ} {S R : Finset ℕ}
    (hS : ∀ k ∈ S, 0 < k ∧ A ≤ w k ∧ w k % 5 = 2) (hSa : Antichain S)
    (hR : ∀ k ∈ R, 0 < k ∧ w k < A ∧ 5 ∣ w k) (hRa : Antichain R) :
    Rep (∑ k ∈ S, w k + ∑ k ∈ R, w k) := by
  classical
  have hdisj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro k hkS hkR
    have h1 := (hS k hkS).2.2
    have h2 := (hR k hkR).2.2
    omega
  have hpos : ∀ k ∈ S ∪ R, 0 < k := by
    intro k hk
    rcases Finset.mem_union.mp hk with h | h
    · exact (hS k h).1
    · exact (hR k h).1
  have hanti : Antichain (S ∪ R) := by
    intro k hk k' hk' hne
    rcases Finset.mem_union.mp hk with h | h <;> rcases Finset.mem_union.mp hk' with h' | h'
    · exact hSa k h k' h' hne
    · exact (B2 ⟨(hR k' h').2.1, (hR k' h').2.2⟩ ⟨(hS k h).2.1, (hS k h).2.2⟩).2
    · exact (B2 ⟨(hR k h).2.1, (hR k h).2.2⟩ ⟨(hS k' h').2.1, (hS k' h').2.2⟩).1
    · exact hRa k h k' h' hne
  rw [← Finset.sum_union hdisj]
  exact rep_of_finset (S ∪ R) hpos hanti

/-- Split of `R1.H2` that matches Takagi-Masao's B1 (powers of two only):
finite part + B1 at `2^e` + a size condition + C3 for multiples of 5 from `5 L0` on. -/
theorem H2_of_C3five (e0 L0 : ℕ) (Afun mfun : ℕ → ℕ)
    (hfin : ∀ n, 200000000000 < n → n < 5 * L0 + 2 ^ e0 → Rep n)
    (hB1 : ∀ e, e0 ≤ e → UpperBand (2 ^ e) (Afun e) (mfun e))
    (hsize : ∀ e, e0 ≤ e → 5 * (L0 + mfun e) ≤ Afun e)
    (hC5 : ∀ j, L0 ≤ j → Rep5 j) :
    ∀ n : ℕ, 200000000000 < n →
      ∃ (j : ℕ) (b : Fin j → ℕ),
        (∀ i, ∃ k : ℕ, 0 < k ∧ b i = a k + 2) ∧
        (∀ i i', i ≠ i' → ¬ b i ∣ b i') ∧
        ∑ i, b i = n := by
  intro n hn
  by_cases hsmall : n < 5 * L0 + 2 ^ e0
  · exact hfin n hn hsmall
  · set T := n - 5 * L0 with hT
    have hT0 : T ≠ 0 := by have := Nat.one_le_two_pow (n := e0); omega
    set e := Nat.log 2 T with he
    have hlo : 2 ^ e ≤ T := Nat.pow_log_le_self 2 hT0
    have hhi : T < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
    have he0 : e0 ≤ e := Nat.le_log_of_pow_le (by norm_num) (by omega)
    obtain ⟨U, hU, hUa, happ⟩ := hB1 e he0
    obtain ⟨S, hSU, hSle, ⟨d, hd⟩, hSlt⟩ := happ T hlo (by rw [pow_succ] at hhi; omega)
    obtain ⟨R, hR, hRa, hRsum⟩ := hC5 (L0 + d) (by omega)
    have hsz := hsize e he0
    have hRlt : ∀ k ∈ R, w k < Afun e := by
      intro k hk
      have h1 : w k ≤ ∑ k ∈ R, w k :=
        Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hk
      have h2 : d < mfun e := by omega
      omega
    have hrep := rep_of_upper_lower (A := Afun e) (S := S) (R := R)
      (fun k hk => hU k (hSU hk)) (fun k hk k' hk' => hUa k (hSU hk) k' (hSU hk'))
      (fun k hk => ⟨(hR k hk).1, hRlt k hk, (hR k hk).2⟩) hRa
    have hsum : ∑ k ∈ S, w k + ∑ k ∈ R, w k = n := by omega
    rw [hsum] at hrep
    exact hrep

end OMA.A41Bands
