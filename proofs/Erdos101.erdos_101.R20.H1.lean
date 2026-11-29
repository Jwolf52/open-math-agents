import OMAReductions.R_Erdos101_erdos_101_R20

-- Step Erdos101.erdos_101.R20.H1: hypothesis H1 of reduction Erdos101.erdos_101.R20
-- Credit: @Jwolf52

open Matrix Finset
open scoped Classical

namespace OMA101R20H1
/-- layer-cake: nonneg upper sums -/
lemma layer {ι : Type*} (s : Finset ι) (y x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (h : ∀ t : ℝ, 0 ≤ ∑ i ∈ s with t ≤ x i, y i) : 0 ≤ ∑ i ∈ s, x i * y i := by
  induction' hk : (s.filter (fun i => 0 < x i)).card using Nat.strong_induction_on with k ih generalizing x
  by_cases he : (s.filter (fun i => 0 < x i)).Nonempty
  · obtain ⟨j, hj, hm⟩ := Finset.exists_min_image _ x he
    rw [mem_filter] at hj
    set x' : ι → ℝ := fun i => if 0 < x i then x i - x j else 0 with hx'
    have pos : ∀ i ∈ s, 0 < x i → x j ≤ x i := fun i hi hp => hm i (mem_filter.2 ⟨hi, hp⟩)
    have h1 : ∑ i ∈ s, x i * y i = ∑ i ∈ s, x' i * y i + x j * ∑ i ∈ s with x j ≤ x i, y i := by
      rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases hp : 0 < x i
      · simp only [hx', hp, pos i hi hp, if_true]; ring
      · have : x i = 0 := le_antisymm (not_lt.1 hp) (hx i hi)
        have : ¬ x j ≤ x i := by linarith
        simp [hx', hp, this, *]
    have h2 : 0 ≤ ∑ i ∈ s, x' i * y i := by
      refine ih _ ?_ x' ?_ ?_ rfl
      · rw [← hk]
        apply Finset.card_lt_card
        refine ⟨fun i hi => ?_, fun hc => ?_⟩
        · rw [mem_filter] at hi ⊢
          refine ⟨hi.1, ?_⟩
          by_contra hp
          simp [hx', hp] at hi
        · have := hc (mem_filter.2 hj)
          rw [mem_filter] at this
          simp [hx', hj.2] at this
      · intro i hi
        by_cases hp : 0 < x i
        · simp only [hx', hp, if_true]; linarith [pos i hi hp]
        · simp [hx', hp]
      · intro t
        by_cases ht : t ≤ 0
        · have := h 0
          have e : ∀ i ∈ s, (t ≤ x' i ↔ 0 ≤ x i) := by
            intro i hi
            refine ⟨fun _ => hx i hi, fun _ => le_trans ht ?_⟩
            by_cases hp : 0 < x i
            · simp only [hx', hp, if_true]; linarith [pos i hi hp]
            · simp [hx', hp]
          rwa [Finset.filter_congr e]
        · have := h (t + x j)
          have e : ∀ i ∈ s, (t ≤ x' i ↔ t + x j ≤ x i) := by
            intro i hi
            by_cases hp : 0 < x i
            · simp only [hx', hp, if_true]; constructor <;> intro <;> linarith
            · simp only [hx', hp, if_false]
              constructor <;> intro <;> linarith
          rwa [Finset.filter_congr e]
    rw [h1]
    have := mul_nonneg hj.2.le (h (x j))
    linarith
  · refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_).symm
    have : x i = 0 := le_antisymm (not_lt.1 fun hp => he ⟨i, mem_filter.2 ⟨hi, hp⟩⟩) (hx i hi)
    simp [this]

lemma layer' {ι : Type*} (s : Finset ι) (y x : ι → ℝ) (h0 : ∑ i ∈ s, y i = 0)
    (h : ∀ t : ℝ, 0 ≤ ∑ i ∈ s with t ≤ x i, y i) : 0 ≤ ∑ i ∈ s, x i * y i := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ i ∈ s, b ≤ x i := by
    refine ⟨-∑ i ∈ s, |x i|, fun i hi => ?_⟩
    have h1 : |x i| ≤ ∑ i ∈ s, |x i| :=
      Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) hi
    linarith [neg_abs_le (x i)]
  have := layer s y (fun i => x i - b) (fun i hi => by linarith [hb i hi]) (fun t => by
    have := h (t + b)
    have e : ∀ i ∈ s, (t ≤ x i - b ↔ t + b ≤ x i) := fun i _ => by constructor <;> intro <;> linarith
    rwa [Finset.filter_congr e])
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h0] at this
  simpa using this

variable {κ : Type*} [Fintype κ] {m : ℕ}

/-- Gram matrix -/
noncomputable def G (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Bᵀ * diagonal (fun i => Real.exp (x i)) * B

lemma quad (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) (u : Fin m → ℝ) :
    u ⬝ᵥ (G B x *ᵥ u) = ∑ i, Real.exp (x i) * (B *ᵥ u) i ^ 2 := by
  have : G B x *ᵥ u = Bᵀ *ᵥ (diagonal (fun i => Real.exp (x i)) *ᵥ (B *ᵥ u)) := by
    simp [G, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [this, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma Gsymm (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) : (G B x)ᵀ = G B x := by
  simp [G, Matrix.mul_assoc]

/-- determinant as sum of squares, scaled -/
lemma det_formula (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) : (m.factorial : ℝ) * (G B x).det =
      ∑ τ : Fin m → κ, (∏ j, Real.exp (x (τ j))) * (B.submatrix τ id).det ^ 2 := by
  have h1 : (G B x).det = ∑ τ : Fin m → κ, (∏ j, Real.exp (x (τ j)) * B (τ j) j) * (B.submatrix τ id).det := by
    have hrow : G B x = Matrix.of fun j => ∑ i, (Real.exp (x i) * B i j) • B i := by
      ext a b
      simp [G, Matrix.mul_apply, Matrix.diagonal, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrow]
    have := (Matrix.detRowAlternating (n := Fin m) (R := ℝ)).toMultilinearMap.map_sum
      (fun (j : Fin m) (i : κ) => (Real.exp (x i) * B i j) • B i)
    change (Matrix.detRowAlternating (n := Fin m) (R := ℝ)).toMultilinearMap _ = _
    refine this.trans (Finset.sum_congr rfl fun τ _ => ?_)
    rw [MultilinearMap.map_smul_univ]
    rfl
  have h2 : ∀ π : Equiv.Perm (Fin m), (G B x).det = ∑ τ : Fin m → κ,
      (∏ j, Real.exp (x (τ j))) * ((Equiv.Perm.sign π : ℤ) : ℝ) * (∏ j, B (τ (π j)) j) * (B.submatrix τ id).det := by
    intro π
    rw [h1, ← Equiv.sum_comp (Equiv.arrowCongr π (Equiv.refl κ)).symm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have e : ((Equiv.arrowCongr π (Equiv.refl κ)).symm τ) = τ ∘ π := by
      ext j; simp [Equiv.arrowCongr]
    rw [e]
    have d : (B.submatrix (τ ∘ π) id).det = ((Equiv.Perm.sign π : ℤ) : ℝ) * (B.submatrix τ id).det := by
      have := Matrix.det_permute π (B.submatrix τ id)
      simpa [Matrix.submatrix_submatrix] using this
    rw [d, Finset.prod_mul_distrib]
    have p : ∏ j, Real.exp (x ((τ ∘ π) j)) = ∏ j, Real.exp (x (τ j)) := 
      Equiv.prod_comp π (fun j => Real.exp (x (τ j)))
    rw [p]
    simp only [Function.comp]
    ring
  calc (m.factorial : ℝ) * (G B x).det = ∑ π : Equiv.Perm (Fin m), (G B x).det := by
        simp [Fintype.card_perm]
    _ = ∑ π : Equiv.Perm (Fin m), ∑ τ : Fin m → κ,
      (∏ j, Real.exp (x (τ j))) * ((Equiv.Perm.sign π : ℤ) : ℝ) * (∏ j, B (τ (π j)) j) * (B.submatrix τ id).det :=
        Finset.sum_congr rfl fun π _ => h2 π
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [sq]
        nth_rewrite 2 [Matrix.det_apply']
        simp only [Matrix.submatrix_apply, id]
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun π _ => by ring

lemma det_lower (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) (σ : Fin m → κ) :
    Real.exp (∑ j, x (σ j)) * (B.submatrix σ id).det ^ 2 ≤ (m.factorial : ℝ) * (G B x).det := by
  rw [det_formula, Real.exp_sum]
  exact Finset.single_le_sum (f := fun τ : Fin m → κ => (∏ j, Real.exp (x (τ j))) * (B.submatrix τ id).det ^ 2)
    (fun τ _ => by positivity) (Finset.mem_univ σ)

lemma Gpos (B : Matrix κ (Fin m) ℝ) (hinj : ∀ u, B *ᵥ u = 0 → u = 0) (x : κ → ℝ) : (G B x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact Gsymm B x
  · intro u hu
    simp only [star_trivial]
    rw [quad]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => by positivity) fun h => hu (hinj u ?_)
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h.symm
    ext i
    have := this i (Finset.mem_univ i)
    simpa [(Real.exp_pos _).ne'] using this

lemma greedy (B : Matrix κ (Fin m) ℝ) (hinj : ∀ u, B *ᵥ u = 0 → u = 0) (hn : 0 < Fintype.card κ)
    (hst : ∀ U : Submodule ℝ (Fin m → ℝ), Module.finrank ℝ U * Fintype.card κ ≤
      m * (univ.filter fun i => ∃ u ∈ U, (B *ᵥ u) i ≠ 0).card) (x : κ → ℝ) :
    ∃ σ : Fin m → κ, (B.submatrix σ id).det ≠ 0 ∧
      (m : ℝ) / Fintype.card κ * ∑ i, x i ≤ ∑ j, x (σ j) := by
  have hne : (univ.filter fun σ : Fin m → κ => (B.submatrix σ id).det ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h' : ∀ σ : Fin m → κ, (B.submatrix σ id).det = 0 := by
      intro σ; by_contra hs
      have : σ ∈ (univ.filter fun σ : Fin m → κ => (B.submatrix σ id).det ≠ 0) := by simp [hs]
      simp [h] at this
    have := det_formula B x
    simp only [h'] at this
    have p := (Gpos B hinj x).det_pos
    have : (m.factorial : ℝ) * (G B x).det = 0 := by simpa using this
    have q : (0:ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    nlinarith [mul_pos q p]
  obtain ⟨σ, hσ, hmax⟩ := Finset.exists_max_image _ (fun σ : Fin m → κ => ∑ j, x (σ j)) hne
  have hd : (B.submatrix σ id).det ≠ 0 := by simpa using hσ
  refine ⟨σ, hd, ?_⟩
  set n := Fintype.card κ
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set y : κ → ℝ := fun i => ((univ.filter fun j => σ j = i).card : ℝ) - m / n
  have cnt : ∀ f : κ → ℝ, ∑ i, f i * ((univ.filter fun j => σ j = i).card : ℝ) = ∑ j, f (σ j) := by
    intro f
    rw [← Finset.sum_fiberwise univ σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => f i) (fun j hj => by rw [(mem_filter.1 hj).2])]
    simp [mul_comm]
  have := layer' univ y x ?_ ?_
  · simp only [y, mul_sub, Finset.sum_sub_distrib, cnt, ← Finset.sum_mul] at this
    linarith
  · have := cnt (fun _ => 1)
    simp only [one_mul] at this
    simp only [y, Finset.sum_sub_distrib, this]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    change (m:ℝ) - n * (m / n) = 0
    field_simp; ring
  · intro t
    set J := univ.filter fun j => t ≤ x (σ j)
    set A := univ.filter fun i => t ≤ x i
    let φ : (Fin m → ℝ) →ₗ[ℝ] (J → ℝ) := LinearMap.pi fun j => (LinearMap.proj (σ j)).comp (Matrix.toLin' B)
    have hφ : ∀ u, u ∈ LinearMap.ker φ ↔ ∀ j, t ≤ x (σ j) → (B *ᵥ u) (σ j) = 0 := by
      intro u
      rw [LinearMap.mem_ker]
      constructor
      · intro h j hj
        have := congrFun h ⟨j, by simp [J, hj]⟩
        simpa [φ] using this
      · intro h
        ext j
        have hj : t ≤ x (σ j) := (mem_filter.1 j.2).2
        simpa [φ] using h j hj
    have hrk : m ≤ Module.finrank ℝ (LinearMap.ker φ) + J.card := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      have h2 := Submodule.finrank_le (LinearMap.range φ)
      simp at h1 h2
      omega
    have hz : ∀ u ∈ LinearMap.ker φ, ∀ i, t ≤ x i → (B *ᵥ u) i = 0 := by
      intro u hu i hi
      rw [hφ] at hu
      set M := B.submatrix σ id with hM
      have hc := Matrix.mulVec_cramer Mᵀ (B i)
      have h2 : (Mᵀ *ᵥ (Mᵀ.cramer (B i))) ⬝ᵥ u = Mᵀ.cramer (B i) ⬝ᵥ (M *ᵥ u) := by
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      rw [hc, Matrix.det_transpose, smul_dotProduct] at h2
      have h3 : Mᵀ.cramer (B i) ⬝ᵥ (M *ᵥ u) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases ha : Mᵀ.cramer (B i) j = 0
        · simp [ha]
        · have hj : t ≤ x (σ j) := by
            refine le_trans hi ?_
            rw [Matrix.cramer_transpose_apply] at ha
            have e : M.updateRow j (B i) = B.submatrix (Function.update σ j i) id := by
              ext a b
              by_cases hab : a = j
              · subst hab; simp
              · simp [hab, hM]
            rw [e] at ha
            have := hmax (Function.update σ j i) (by simpa using ha)
            have s1 : ∑ a, x (Function.update σ j i a) = x i + ∑ a ∈ univ.erase j, x (σ a) := by
              rw [← Finset.add_sum_erase _ _ (mem_univ j)]
              simp only [Function.update_self]
              congr 1
              refine Finset.sum_congr rfl fun a ha => ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
            have s2 : ∑ a, x (σ a) = x (σ j) + ∑ a ∈ univ.erase j, x (σ a) :=
              (Finset.add_sum_erase _ _ (mem_univ j)).symm
            linarith
          have : (M *ᵥ u) j = 0 := hu j hj
          simp [this]
      rw [h3] at h2
      rcases smul_eq_zero.1 h2 with h | h
      · exact absurd h hd
      · exact h
    have hs := hst (LinearMap.ker φ)
    have hcard : (univ.filter fun i => ∃ u ∈ LinearMap.ker φ, (B *ᵥ u) i ≠ 0).card + A.card ≤ n := by
      rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_univ _
      · rw [Finset.disjoint_left]
        rintro i hi hA
        obtain ⟨u, hu, hne⟩ := (mem_filter.1 hi).2
        exact hne (hz u hu i (mem_filter.1 hA).2)
    have hy : ∑ i with t ≤ x i, y i = J.card - m / n * A.card := by
      simp only [y, Finset.sum_sub_distrib]
      have := cnt (fun i => if t ≤ x i then 1 else 0)
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter] at this
      rw [this]
      simp [J, A, Finset.sum_boole, mul_comm]
    rw [hy]
    have r1 : (m:ℝ) ≤ Module.finrank ℝ (LinearMap.ker φ) + J.card := by exact_mod_cast hrk
    have r2 : (Module.finrank ℝ (LinearMap.ker φ) : ℝ) * n ≤ m * (n - A.card) := by
      have a1 : (Module.finrank ℝ (LinearMap.ker φ) : ℝ) * n ≤ m * ((univ.filter fun i => ∃ u ∈ LinearMap.ker φ, (B *ᵥ u) i ≠ 0).card : ℝ) := by exact_mod_cast hs
      have a2 : ((univ.filter fun i => ∃ u ∈ LinearMap.ker φ, (B *ᵥ u) i ≠ 0).card : ℝ) + A.card ≤ n := by exact_mod_cast hcard
      exact a1.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m))
    have : (m:ℝ) / n * A.card ≤ J.card := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn']
      nlinarith
    linarith

/-- leverage -/
noncomputable def lev (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) (i : κ) : ℝ :=
  Real.exp (x i) * (B i ⬝ᵥ ((G B x)⁻¹ *ᵥ B i))

lemma Gupdate (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) (i : κ) (h : ℝ) :
    G B (Function.update x i (x i + h)) = G B x + replicateCol Unit ((Real.exp (x i) * (Real.exp h - 1)) • B i) * replicateRow Unit (B i) := by
  ext a b
  simp only [G, Matrix.mul_apply, Matrix.diagonal, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
    Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ (fun j => B j a * Real.exp (x j) * B j b) (mem_univ i)]
  have : ∑ j ∈ univ.erase i, B j a * Real.exp (Function.update x i (x i + h) j) * B j b = ∑ j ∈ univ.erase i, B j a * Real.exp (x j) * B j b := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this, Function.update_self, Real.exp_add]
  ring

lemma det_update (B : Matrix κ (Fin m) ℝ) (hinj : ∀ u, B *ᵥ u = 0 → u = 0) (x : κ → ℝ) (i : κ) (h : ℝ) :
    (G B (Function.update x i (x i + h))).det = (G B x).det * (1 + (Real.exp h - 1) * lev B x i) := by
  rw [Gupdate, Matrix.det_add_replicateCol_mul_replicateRow (Gpos B hinj x).det_pos.ne'.isUnit]
  congr 1
  rw [Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, lev]
  congr 1
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul, dotProduct, mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma weights (B : Matrix κ (Fin m) ℝ) (hinj : ∀ u, B *ᵥ u = 0 → u = 0) (hn : 0 < Fintype.card κ)
    (hst : ∀ U : Submodule ℝ (Fin m → ℝ), Module.finrank ℝ U * Fintype.card κ ≤
      m * (univ.filter fun i => ∃ u ∈ U, (B *ᵥ u) i ≠ 0).card) (δ : ℝ) (hδ : 0 < δ) :
    ∃ x : κ → ℝ, ∀ i, |lev B x i - (m : ℝ) / Fintype.card κ| ≤ δ := by
  set β : ℝ := (m : ℝ) / Fintype.card κ
  set f : (κ → ℝ) → ℝ := fun x => Real.log (G B x).det - β * ∑ i, x i
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, C ≤ f x := by
    refine ⟨-∑ σ : Fin m → κ, |Real.log ((B.submatrix σ id).det ^ 2 / m.factorial)|, fun x => ?_⟩
    obtain ⟨σ, hd, hs⟩ := greedy B hinj hn hst x
    have hl := det_lower B x σ
    have q : (0:ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    have d2 : 0 < (B.submatrix σ id).det ^ 2 := by positivity
    have hl2 : Real.exp (∑ j, x (σ j)) * ((B.submatrix σ id).det ^ 2 / m.factorial) ≤ (G B x).det := by
      rw [← mul_div_assoc, div_le_iff₀ q]; linarith
    have hl3 := Real.log_le_log (by positivity) hl2
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hl3
    have hl4 : |Real.log ((B.submatrix σ id).det ^ 2 / m.factorial)| ≤ ∑ σ : Fin m → κ, |Real.log ((B.submatrix σ id).det ^ 2 / m.factorial)| :=
      Finset.single_le_sum (f := fun σ : Fin m → κ => |Real.log ((B.submatrix σ id).det ^ 2 / m.factorial)|) (fun _ _ => abs_nonneg _) (mem_univ σ)
    have := neg_abs_le (Real.log ((B.submatrix σ id).det ^ 2 / m.factorial))
    simp only [f]
    linarith
  set D : ℝ := f 0 - C + 1
  have hD : 0 < D := by have := hC 0; simp only [D]; linarith
  set ε : ℝ := δ ^ 2 / (4 * D)
  have hε : 0 < ε := by positivity
  set F : (κ → ℝ) → ℝ := fun x => f x + ε * ∑ i, x i ^ 2
  have hcont : Continuous F := by
    have hG : Continuous fun x : κ → ℝ => (G B x).det := by
      unfold G
      fun_prop
    have : Continuous fun x : κ → ℝ => Real.log (G B x).det := hG.log fun x => (Gpos B hinj x).det_pos.ne'
    simp only [F, f]
    fun_prop
  have hlim : Filter.Tendsto F (Filter.cocompact _) Filter.atTop := by
    have h1 : Filter.Tendsto (fun x : κ → ℝ => C + ε * ‖x‖ ^ 2) (Filter.cocompact _) Filter.atTop := by
      refine Filter.tendsto_atTop_add_const_left _ _ (Filter.Tendsto.const_mul_atTop hε ?_)
      exact (Filter.tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop)
    refine Filter.tendsto_atTop_mono (fun x => ?_) h1
    have : ‖x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
      have hs : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have : ‖x‖ ≤ Real.sqrt (∑ i, x i ^ 2) := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
        rw [Real.norm_eq_abs]
        exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i))
      calc ‖x‖ ^ 2 ≤ (Real.sqrt (∑ i, x i ^ 2)) ^ 2 := by gcongr
        _ = _ := Real.sq_sqrt hs
    have := hC x
    simp only [F]
    nlinarith
  obtain ⟨x, hx⟩ := hcont.exists_forall_le hlim
  refine ⟨x, fun i => ?_⟩
  have hder : lev B x i - β + ε * (2 * x i) = 0 := by
    set g : ℝ → ℝ := fun h => Real.log (G B x).det + Real.log (1 + (Real.exp h - 1) * lev B x i) - β * (∑ j, x j + h) + ε * (∑ j, x j ^ 2 + 2 * x i * h + h ^ 2)
    have hg : ∀ h, g h = F (Function.update x i (x i + h)) := by
      intro h
      have p1 := (Gpos B hinj x).det_pos
      have p2 := (Gpos B hinj (Function.update x i (x i + h))).det_pos
      rw [det_update B hinj] at p2
      have p3 : 0 < 1 + (Real.exp h - 1) * lev B x i := (mul_pos_iff_of_pos_left p1).1 p2
      have s1 : ∑ j, Function.update x i (x i + h) j = ∑ j, x j + h := by
        rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ x (mem_univ i), Function.update_self,
          Finset.sum_congr rfl (fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) (x i + h) x)]
        ring
      have s2 : ∑ j, Function.update x i (x i + h) j ^ 2 = ∑ j, x j ^ 2 + 2 * x i * h + h ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ (fun j => x j ^ 2) (mem_univ i), Function.update_self,
          Finset.sum_congr rfl (g := fun j => x j ^ 2) (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
        ring
      simp only [g, F, f]
      rw [det_update B hinj, Real.log_mul p1.ne' p3.ne', s1, s2]
    have hmin : IsLocalMin g 0 := by
      refine Filter.Eventually.of_forall fun h => ?_
      rw [hg, hg]
      simpa using hx _
    have hd : HasDerivAt g (lev B x i - β + ε * (2 * x i)) 0 := by
      have e1 : HasDerivAt (fun h => 1 + (Real.exp h - 1) * lev B x i) (lev B x i) 0 := by
        have := (((Real.hasDerivAt_exp 0).sub_const 1).mul_const (lev B x i)).const_add 1
        simpa using this
      have e2 := e1.log (by simp)
      have e3 := ((hasDerivAt_id (0:ℝ)).const_add (∑ j, x j)).const_mul β
      have e4 := ((((hasDerivAt_id (0:ℝ)).const_mul (2 * x i)).const_add (∑ j, x j ^ 2)).add ((hasDerivAt_id (0:ℝ)).pow 2)).const_mul ε
      have := ((e2.const_add (Real.log (G B x).det)).sub e3).add e4
      exact HasDerivAt.congr_deriv (f := g) this (by simp)
    exact hmin.hasDerivAt_eq_zero hd
  have hb : (ε * (2 * x i)) ^ 2 ≤ δ ^ 2 := by
    have h0 := hx 0
    have h1 := hC x
    have h2 : x i ^ 2 ≤ ∑ j, x j ^ 2 := Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
    have h3 : ε * x i ^ 2 ≤ D := by
      have : F 0 = f 0 := by simp [F]
      rw [this] at h0
      simp only [F] at h0
      have := mul_le_mul_of_nonneg_left h2 hε.le
      simp only [D]; linarith
    have h4 : ε * (4 * D) = δ ^ 2 := by simp only [ε]; field_simp
    calc (ε * (2 * x i)) ^ 2 = 4 * ε * (ε * x i ^ 2) := by ring
      _ ≤ 4 * ε * D := by gcongr
      _ = δ ^ 2 := by rw [← h4]; ring
  have : lev B x i - β = -(ε * (2 * x i)) := by linarith
  rw [this, abs_neg]
  exact abs_le_of_sq_le_sq hb hδ.le

/-- projection kernel -/
noncomputable def Pm (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) (i j : κ) : ℝ :=
  Real.exp (x i / 2) * Real.exp (x j / 2) * (B i ⬝ᵥ ((G B x)⁻¹ *ᵥ B j))

lemma exp_half (a : ℝ) : Real.exp (a / 2) * Real.exp (a / 2) = Real.exp a := by
  rw [← Real.exp_add]; congr 1; ring

lemma Pm_diag (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) (i : κ) : Pm B x i i = lev B x i := by
  rw [Pm, exp_half, lev]

lemma Pm_symm (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) (i j : κ) : Pm B x i j = Pm B x j i := by
  have : B i ⬝ᵥ ((G B x)⁻¹ *ᵥ B j) = B j ⬝ᵥ ((G B x)⁻¹ *ᵥ B i) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, Gsymm, dotProduct_comm]
  rw [Pm, Pm, this]; ring

lemma Pm_sq (B : Matrix κ (Fin m) ℝ) (hinj : ∀ u, B *ᵥ u = 0 → u = 0) (x : κ → ℝ) (i : κ) :
    ∑ j, Pm B x i j ^ 2 = lev B x i := by
  have hdet : IsUnit (G B x).det := (Gpos B hinj x).det_pos.ne'.isUnit
  have q := quad B x ((G B x)⁻¹ *ᵥ B i)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, dotProduct_comm] at q
  rw [lev, q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pm_symm, Pm, ← exp_half (x i), ← exp_half (x j)]
  change _ = _ * (_ * (B j ⬝ᵥ _) ^ 2)
  ring

lemma lev_sum (B : Matrix κ (Fin m) ℝ) (hinj : ∀ u, B *ᵥ u = 0 → u = 0) (x : κ → ℝ) :
    ∑ i, lev B x i = m := by
  have hdet : IsUnit (G B x).det := (Gpos B hinj x).det_pos.ne'.isUnit
  have h : (G B x * (G B x)⁻¹).trace = m := by
    rw [Matrix.mul_nonsing_inv _ hdet]; simp
  rw [← h, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply (M := G B x)]
  have hG : ∀ a b, G B x a b = ∑ i, Real.exp (x i) * (B i a * B i b) := by
    intro a b
    simp [G, Matrix.mul_apply, Matrix.diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hG, lev, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  have hsy : ∀ a b, (G B x)⁻¹ a b = (G B x)⁻¹ b a := by
    intro a b
    have := congrFun (congrFun (Matrix.transpose_nonsing_inv (G B x)) a) b
    rw [Gsymm, Matrix.transpose_apply] at this
    exact this.symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hsy a b]; ring

/-- A symmetric block with a kernel vector has large off-diagonal mass. -/
lemma block (s : Finset κ) (hs : s.card ≤ 4) (P : κ → κ → ℝ) (c : κ → ℝ)
    (hc : ∃ i ∈ s, c i ≠ 0) (hk : ∀ j ∈ s, ∑ i ∈ s, c i * P i j = 0) :
    (∑ i ∈ s, P i i) ^ 2 ≤ ((s.card : ℝ) - 1) * ∑ i ∈ s, ∑ j ∈ s, P i j ^ 2 := by
  set N : ℝ := ∑ i ∈ s, c i ^ 2
  have hN : 0 < N := by
    obtain ⟨i, hi, h⟩ := hc
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => c i ^ 2) (fun i _ => sq_nonneg _) hi)
  set Q : κ → κ → ℝ := fun i j => (if i = j then 1 else 0) - c i * c j / N
  have h1 : ∑ i ∈ s, ∑ j ∈ s, P i j * Q i j = ∑ i ∈ s, P i i := by
    simp only [Q, mul_sub, Finset.sum_sub_distrib]
    have e1 : ∑ i ∈ s, ∑ j ∈ s, P i j * (if i = j then 1 else 0) = ∑ i ∈ s, P i i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [hi]
    have e2 : ∑ i ∈ s, ∑ j ∈ s, P i j * (c i * c j / N) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ∑ i ∈ s, P i j * (c i * c j / N) = (c j / N) * ∑ i ∈ s, c i * P i j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hk j hj, mul_zero]
    rw [e1, e2, sub_zero]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, Q i j ^ 2 = (s.card : ℝ) - 1 := by
    have : ∀ i ∈ s, ∑ j ∈ s, Q i j ^ 2 = 1 - c i ^ 2 / N := by
      intro i hi
      have e : ∀ j ∈ s, Q i j ^ 2 = (if i = j then 1 - 2 * (c i * c j / N) else 0) + c i ^ 2 / N ^ 2 * c j ^ 2 := by
        intro j _
        simp only [Q]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq, hi, if_true]
      change _ + _ * N = _
      field_simp; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_div]
    change _ - N / N = _
    rw [div_self hN.ne']; simp
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (s ×ˢ s) (fun p => P p.1 p.2) (fun p => Q p.1 p.2)
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at cs
  simp only at cs
  rw [h1, h2] at cs
  linarith

theorem stable (B : Matrix κ (Fin m) ℝ) (hm : 0 < m) (hinj : ∀ u, B *ᵥ u = 0 → u = 0)
    (hrow : ∀ i, B i ≠ 0)
    (hst : ∀ U : Submodule ℝ (Fin m → ℝ), Module.finrank ℝ U * Fintype.card κ ≤
      m * (univ.filter fun i => ∃ u ∈ U, (B *ᵥ u) i ≠ 0).card)
    {Λ : Type*} [Fintype Λ] (s : Λ → Finset κ) (c : Λ → κ → ℝ) (h4 : ∀ l, (s l).card ≤ 4)
    (hpair : ∀ l l', l ≠ l' → (s l ∩ s l').card ≤ 1)
    (hc : ∀ l, ∀ i ∈ s l, c l i ≠ 0) (hrel : ∀ l, ∑ i ∈ s l, c l i • B i = 0)
    (k : ℕ) (hdeg : ∀ i, k ≤ (univ.filter fun l => i ∈ s l).card) :
    m * (k + 3) ≤ 3 * Fintype.card κ := by
  have hn : 0 < Fintype.card κ := by
    by_contra h
    have h0 : Fintype.card κ = 0 := by omega
    have : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
    have := hinj (fun _ => 1) (by ext i; exact isEmptyElim i)
    have := congrFun this ⟨0, hm⟩
    simp at this
  set n := Fintype.card κ with hnd
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set β : ℝ := (m : ℝ) / n with hβ
  have hβ0 : 0 < β := by positivity
  have hs2 : ∀ l, (s l).Nonempty → 2 ≤ (s l).card := by
    intro l hne
    by_contra h
    have h1 : (s l).card = 1 := by have := hne.card_pos; omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
    have := hrel l
    rw [hi, Finset.sum_singleton] at this
    rcases smul_eq_zero.1 this with h | h
    · exact hc l i (by simp [hi]) h
    · exact hrow i h
  -- main inequality for each small δ
  have main : ∀ δ : ℝ, 0 < δ → δ < β / 100 →
      (n : ℝ) * k * (4 / 3 * (β - δ) ^ 2 - (β + δ) ^ 2) ≤ m - n * (β - δ) ^ 2 := by
    intro δ hδ hδ2
    obtain ⟨x, hx⟩ := weights B hinj hn hst δ hδ
    have hlo : ∀ i, β - δ ≤ lev B x i := fun i => by have := (abs_le.1 (hx i)).1; linarith
    have hhi : ∀ i, lev B x i ≤ β + δ := fun i => by have := (abs_le.1 (hx i)).2; linarith
    set γ : ℝ := 4 / 3 * (β - δ) ^ 2 - (β + δ) ^ 2
    have hoff : ∀ l, (s l).card * γ ≤ ∑ p ∈ (s l).offDiag, Pm B x p.1 p.2 ^ 2 := by
      intro l
      by_cases hne : (s l).Nonempty
      swap
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
      have c2 := hs2 l hne
      have bl := block (s l) (h4 l) (Pm B x) (fun i => c l i * Real.exp (-(x i / 2)))
        (by obtain ⟨i, hi⟩ := hne; exact ⟨i, hi, mul_ne_zero (hc l i hi) (Real.exp_pos _).ne'⟩)
        (by
          intro j _
          have r := congrArg (fun v => v ⬝ᵥ ((G B x)⁻¹ *ᵥ B j)) (hrel l)
          simp only [zero_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul] at r
          have : ∀ i ∈ s l, c l i * Real.exp (-(x i / 2)) * Pm B x i j = Real.exp (x j / 2) * (c l i * (B i ⬝ᵥ ((G B x)⁻¹ *ᵥ B j))) := by
            intro i _
            have : Real.exp (-(x i / 2)) * Real.exp (x i / 2) = 1 := by rw [← Real.exp_add]; simp
            rw [Pm]
            linear_combination (c l i * Real.exp (x j / 2) * (B i ⬝ᵥ ((G B x)⁻¹ *ᵥ B j))) * this
          rw [Finset.sum_congr rfl this, ← Finset.mul_sum, r, mul_zero])
      have split : ∑ i ∈ s l, ∑ j ∈ s l, Pm B x i j ^ 2 = ∑ p ∈ (s l).offDiag, Pm B x p.1 p.2 ^ 2 + ∑ i ∈ s l, lev B x i ^ 2 := by
        rw [← Finset.sum_product', ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag, add_comm]
        simp only [Pm_diag]
      rw [split] at bl
      simp only [Pm_diag] at bl
      have c2' : (2:ℝ) ≤ (s l).card := by exact_mod_cast c2
      have c4' : ((s l).card : ℝ) ≤ 4 := by exact_mod_cast h4 l
      have b1 : (s l).card * (β - δ) ≤ ∑ i ∈ s l, lev B x i := by
        have := Finset.card_nsmul_le_sum (s l) (lev B x) (β - δ) (fun i _ => hlo i)
        simpa using this
      have b2 : ∑ i ∈ s l, lev B x i ^ 2 ≤ (s l).card * (β + δ) ^ 2 := by
        have := Finset.sum_le_card_nsmul (s l) (fun i => lev B x i ^ 2) ((β + δ) ^ 2) (fun i _ => by
          have := hlo i; have := hhi i; gcongr; linarith)
        simpa using this
      have b3 : ((s l).card * (β - δ)) ^ 2 ≤ (∑ i ∈ s l, lev B x i) ^ 2 := by
        have : 0 ≤ (s l).card * (β - δ) := mul_nonneg (by linarith) (by linarith)
        gcongr
      set q : ℝ := ((s l).card : ℝ)
      set O := ∑ p ∈ (s l).offDiag, Pm B x p.1 p.2 ^ 2
      set E2 := ∑ i ∈ s l, lev B x i ^ 2
      have b4 : (q * (β - δ)) ^ 2 ≤ (q - 1) * (O + E2) := b3.trans bl
      have b5 : q * (4 / 3 * (β - δ) ^ 2) ≤ O + E2 := by
        have : (q - 1) * (q * (4 / 3 * (β - δ) ^ 2)) ≤ (q - 1) * (O + E2) := by
          refine le_trans ?_ b4
          have : 0 ≤ (β - δ) ^ 2 * q * (4 - q) := by
            have : 0 ≤ 4 - q := by linarith
            have : 0 ≤ q := by linarith
            positivity
          nlinarith
        exact le_of_mul_le_mul_left this (by linarith)
      simp only [γ]
      linarith
    have hγ : 0 ≤ γ := by simp only [γ]; nlinarith
    have hdisj : ∑ l, ∑ p ∈ (s l).offDiag, Pm B x p.1 p.2 ^ 2 ≤ ∑ p ∈ (univ : Finset κ).offDiag, Pm B x p.1 p.2 ^ 2 := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => sq_nonneg _)
        obtain ⟨l, _, h⟩ := Finset.mem_biUnion.1 hp
        rw [Finset.mem_offDiag] at h ⊢
        exact ⟨mem_univ _, mem_univ _, h.2.2⟩
      · intro l _ l' _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro p hp hp'
        rw [Finset.mem_offDiag] at hp hp'
        have := hpair l l' hne
        have : 1 < (s l ∩ s l').card := Finset.one_lt_card.2 ⟨p.1, mem_inter.2 ⟨hp.1, hp'.1⟩, p.2, mem_inter.2 ⟨hp.2.1, hp'.2.1⟩, hp.2.2⟩
        omega
    have htot : ∑ p ∈ (univ : Finset κ).offDiag, Pm B x p.1 p.2 ^ 2 = m - ∑ i, lev B x i ^ 2 := by
      have e : ∑ i, ∑ j, Pm B x i j ^ 2 = m := by
        rw [Finset.sum_congr rfl fun i _ => Pm_sq B hinj x i, lev_sum B hinj x]
      rw [← Finset.sum_product', ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag] at e
      simp only [Pm_diag] at e
      linarith
    have hl2 : n * (β - δ) ^ 2 ≤ ∑ i, lev B x i ^ 2 := by
      have := Finset.card_nsmul_le_sum univ (fun i => lev B x i ^ 2) ((β - δ) ^ 2) (fun i _ => by
        have := hlo i; have : 0 ≤ β - δ := by linarith
        gcongr)
      simpa [hnd] using this
    have hcount : (n : ℝ) * k ≤ ∑ l, ((s l).card : ℝ) := by
      have : n * k ≤ ∑ l, (s l).card := by
        have e : ∑ l, (s l).card = ∑ i, (univ.filter fun l => i ∈ s l).card := by
          simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.sum_filter]; simp
        rw [e, hnd, ← Finset.card_univ, ← smul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun i _ => hdeg i
      exact_mod_cast this
    calc (n : ℝ) * k * γ ≤ (∑ l, ((s l).card : ℝ)) * γ := by gcongr
      _ = ∑ l, ((s l).card : ℝ) * γ := Finset.sum_mul _ _ _
      _ ≤ ∑ l, ∑ p ∈ (s l).offDiag, Pm B x p.1 p.2 ^ 2 := Finset.sum_le_sum fun l _ => hoff l
      _ ≤ _ := hdisj
      _ = _ := htot
      _ ≤ _ := by linarith
  have lim : (n : ℝ) * k * (4 / 3 * (β - 0) ^ 2 - (β + 0) ^ 2) ≤ m - n * (β - 0) ^ 2 := by
    have t1 : Filter.Tendsto (fun δ : ℝ => (n : ℝ) * k * (4 / 3 * (β - δ) ^ 2 - (β + δ) ^ 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((n : ℝ) * k * (4 / 3 * (β - 0) ^ 2 - (β + 0) ^ 2))) :=
      ((by fun_prop : Continuous fun δ : ℝ => (n : ℝ) * k * (4 / 3 * (β - δ) ^ 2 - (β + δ) ^ 2)).tendsto 0).mono_left nhdsWithin_le_nhds
    have t2 : Filter.Tendsto (fun δ : ℝ => (m : ℝ) - n * (β - δ) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((m : ℝ) - n * (β - 0) ^ 2)) :=
      ((by fun_prop : Continuous fun δ : ℝ => (m : ℝ) - n * (β - δ) ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto t1 t2 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < β / 100 by positivity)] with δ hδ
    exact main δ hδ.1 hδ.2
  have hmb : (m : ℝ) = n * β := by rw [hβ]; field_simp
  have h1 : (n : ℝ) * β * (β * (k + 3)) ≤ n * β * 3 := by
    rw [hmb] at lim
    nlinarith
  have h2 : β * (k + 3) ≤ 3 := le_of_mul_le_mul_left h1 (by positivity)
  have h3 : (m : ℝ) * (k + 3) ≤ 3 * n := by
    rw [hmb]
    nlinarith
  exact_mod_cast h3

theorem rank_bound {ι : Type} [Fintype ι] (K : Submodule ℝ (ι → ℝ))
    {Λ : Type*} [Fintype Λ] (s : Λ → Finset ι) (c : Λ → ι → ℝ) (h4 : ∀ l, (s l).card ≤ 4)
    (hpair : ∀ l l', l ≠ l' → (s l ∩ s l').card ≤ 1)
    (hc : ∀ l, ∀ i ∈ s l, c l i ≠ 0) (hrel : ∀ l, ∀ f ∈ K, ∑ i ∈ s l, c l i * f i = 0)
    (k : ℕ) (hdeg : ∀ i, k ≤ (univ.filter fun l => i ∈ s l).card) :
    Module.finrank ℝ K * (k + 3) ≤ 3 * Fintype.card ι := by
  by_cases hK : Module.finrank ℝ K = 0
  · simp [hK]
  let supp : Submodule ℝ (ι → ℝ) → Finset ι := fun U => univ.filter fun i => ∃ f ∈ U, f i ≠ 0
  let S : Finset (ℕ × ℕ) := ((range (Fintype.card ι + 1)) ×ˢ (range (Module.finrank ℝ K + 1))).filter
    fun p => ∃ U : Submodule ℝ (ι → ℝ), U ≤ K ∧ 0 < Module.finrank ℝ U ∧ (supp U).card = p.1 ∧ Module.finrank ℝ U = p.2
  have mem : ∀ U : Submodule ℝ (ι → ℝ), U ≤ K → 0 < Module.finrank ℝ U → ((supp U).card, Module.finrank ℝ U) ∈ S := by
    intro U hU hp
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ _)), mem_range.2 (Nat.lt_succ_of_le (Submodule.finrank_mono hU))⟩, U, hU, hp, rfl, rfl⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image S (fun p => (p.1 : ℝ) / p.2) ⟨_, mem K le_rfl (Nat.pos_of_ne_zero hK)⟩
  obtain ⟨K', hK', hpos, hp1, hp2⟩ := (mem_filter.1 hp).2
  have slope : ∀ U : Submodule ℝ (ι → ℝ), U ≤ K → Module.finrank ℝ U * (supp K').card ≤ Module.finrank ℝ K' * (supp U).card := by
    intro U hU
    by_cases h0 : Module.finrank ℝ U = 0
    · simp [h0]
    have h0' := Nat.pos_of_ne_zero h0
    have := hmin _ (mem U hU h0')
    simp only [← hp1, ← hp2] at this
    rw [div_le_div_iff₀ (by exact_mod_cast hpos) (by exact_mod_cast h0')] at this
    have : (supp K').card * Module.finrank ℝ U ≤ (supp U).card * Module.finrank ℝ K' := by exact_mod_cast this
    linarith
  let b := Module.finBasis ℝ K'
  obtain ⟨κ, iκ, e, he⟩ : ∃ (κ : Type) (_ : Fintype κ) (e : κ ↪ ι), univ.map e = supp K' :=
    ⟨{i // i ∈ supp K'}, inferInstance, Function.Embedding.subtype _, by ext i; simp⟩
  have hin : ∀ i : κ, e i ∈ supp K' := fun i => he ▸ Finset.mem_map_of_mem e (mem_univ i)
  have hex : ∀ i ∈ supp K', ∃ a, e a = i := fun i hi => by
    rw [← he] at hi; obtain ⟨a, _, h⟩ := Finset.mem_map.1 hi; exact ⟨a, h⟩
  let B : Matrix κ (Fin (Module.finrank ℝ K')) ℝ := fun i j => (b j : ι → ℝ) (e i)
  let Φ : (Fin (Module.finrank ℝ K') → ℝ) →ₗ[ℝ] (ι → ℝ) := K'.subtype.comp b.equivFun.symm.toLinearMap
  have hΦinj : Function.Injective Φ := (Subtype.val_injective).comp b.equivFun.symm.injective
  have hΦ : ∀ u, ∀ i : κ, (B *ᵥ u) i = Φ u (e i) := by
    intro u i
    simp [Φ, B, mulVec, dotProduct, Module.Basis.equivFun_symm_apply, Finset.sum_apply, mul_comm]
  have hΦm : ∀ u, Φ u ∈ K' := fun u => (b.equivFun.symm u).2
  have hκ : Fintype.card κ = (supp K').card := by rw [← he, Finset.card_map, Finset.card_univ]
  have st := stable B hpos ?_ ?_ ?_ (fun l => univ.filter fun i : κ => e i ∈ s l) (fun l i => c l (e i)) ?_ ?_ ?_ ?_ k ?_
  · rw [hκ] at st
    have h1 := slope K le_rfl
    have h2 : (supp K).card ≤ Fintype.card ι := Finset.card_le_univ _
    have h3 : Module.finrank ℝ K * Module.finrank ℝ K' * (k + 3) ≤ Module.finrank ℝ K' * (3 * Fintype.card ι) := by
      calc _ = Module.finrank ℝ K * (Module.finrank ℝ K' * (k + 3)) := by ring
        _ ≤ Module.finrank ℝ K * (3 * (supp K').card) := by gcongr
        _ = 3 * (Module.finrank ℝ K * (supp K').card) := by ring
        _ ≤ 3 * (Module.finrank ℝ K' * (supp K).card) := by gcongr
        _ ≤ 3 * (Module.finrank ℝ K' * Fintype.card ι) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left (by linarith) hpos
  · intro u hu
    refine hΦinj ?_
    rw [map_zero]
    ext i
    by_cases hi : i ∈ supp K'
    · obtain ⟨a, rfl⟩ := hex i hi
      have := congrFun hu a
      rw [hΦ] at this
      exact this
    · by_contra hne
      exact hi (mem_filter.2 ⟨mem_univ _, Φ u, hΦm u, hne⟩)
  · intro i hi
    obtain ⟨f, hf, hne⟩ := (mem_filter.1 (hin i)).2
    apply hne
    have e' : Φ (b.equivFun ⟨f, hf⟩) = f := by simp [Φ]
    rw [← e', ← hΦ]
    simp [mulVec, hi]
  · intro U
    have := slope (U.map Φ) (by
      rintro _ ⟨u, _, rfl⟩
      exact hK' (hΦm u))
    have hfr : Module.finrank ℝ (U.map Φ) = Module.finrank ℝ U :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Φ hΦinj U)).symm
    rw [hfr] at this
    rw [hκ]
    refine this.trans (Nat.mul_le_mul_left _ ?_)
    rw [← Finset.card_map e]
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨_, ⟨u, hu, rfl⟩, hne⟩ := (mem_filter.1 hi).2
    have hi' : i ∈ supp K' := mem_filter.2 ⟨mem_univ _, Φ u, hΦm u, hne⟩
    obtain ⟨a, rfl⟩ := hex i hi'
    refine Finset.mem_map_of_mem e (mem_filter.2 ⟨mem_univ _, u, hu, ?_⟩)
    rw [hΦ]; exact hne
  · intro l
    refine le_trans ?_ (h4 l)
    rw [← Finset.card_map e]
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
    exact (mem_filter.1 ha).2
  · intro l l' hne
    refine le_trans ?_ (hpair l l' hne)
    rw [← Finset.card_map e]
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
    have ha' := Finset.mem_inter.1 ha
    exact Finset.mem_inter.2 ⟨(mem_filter.1 ha'.1).2, (mem_filter.1 ha'.2).2⟩
  · intro l i hi
    exact hc l (e i) (mem_filter.1 hi).2
  · intro l
    ext j
    have hr := hrel l (b j) (hK' (b j).2)
    have e' : ∑ i : κ with e i ∈ s l, c l (e i) * (b j : ι → ℝ) (e i) = ∑ i ∈ s l, c l i * (b j : ι → ℝ) i := by
      rw [← Finset.sum_map _ e (fun i => c l i * (b j : ι → ℝ) i)]
      refine Finset.sum_subset (fun i hi => ?_) (fun i hi hn => ?_)
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
        exact (mem_filter.1 ha).2
      · by_contra hne
        have hi' : i ∈ supp K' := mem_filter.2 ⟨mem_univ _, b j, (b j).2, right_ne_zero_of_mul hne⟩
        obtain ⟨a, rfl⟩ := hex i hi'
        exact hn (Finset.mem_map_of_mem e (mem_filter.2 ⟨mem_univ _, hi⟩))
    rw [hr] at e'
    simpa [Finset.sum_apply, B] using e'
  · intro i
    refine (hdeg (e i)).trans (Finset.card_le_card fun l hl => ?_)
    exact mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hl).2⟩⟩

open EuclideanGeometry

lemma dd {ι : Type} (s : Finset ι) (hs : s.card = 4) (t : ι → ℝ) (ht : Set.InjOn t s) :
    ∃ c : ι → ℝ, (∀ i ∈ s, c i ≠ 0) ∧ ∀ α β γ : ℝ, ∑ i ∈ s, c i * (α + β * t i + γ * t i ^ 2) = 0 := by
  obtain ⟨w, x, y, z, hwx, hwy, hwz, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_four.1 hs
  have ne : ∀ a ∈ ({w, x, y, z} : Finset ι), ∀ b ∈ ({w, x, y, z} : Finset ι), a ≠ b → t a - t b ≠ 0 :=
    fun a ha b hb hab h => hab (ht ha hb (sub_eq_zero.1 h))
  have h1 := ne w (by simp) x (by simp) hwx
  have h2 := ne w (by simp) y (by simp) hwy
  have h3 := ne w (by simp) z (by simp) hwz
  have h4 := ne x (by simp) y (by simp) hxy
  have h5 := ne x (by simp) z (by simp) hxz
  have h6 := ne y (by simp) z (by simp) hyz
  refine ⟨fun i => if i = w then (t x - t y) * (t x - t z) * (t y - t z)
    else if i = x then -((t w - t y) * (t w - t z) * (t y - t z))
    else if i = y then (t w - t x) * (t w - t z) * (t x - t z)
    else -((t w - t x) * (t w - t y) * (t x - t y)), ?_, ?_⟩
  · intro i _
    simp only
    split_ifs
    · exact mul_ne_zero (mul_ne_zero h4 h5) h6
    · exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero h2 h3) h6)
    · exact mul_ne_zero (mul_ne_zero h1 h3) h5
    · exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero h1 h2) h4)
  · intro α β γ
    rw [Finset.sum_insert (by simp [hwx, hwy, hwz]), Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]), Finset.sum_singleton]
    simp only [if_true, if_neg hwx.symm, if_neg hwy.symm, if_neg hwz.symm, if_neg hxy.symm, if_neg hxz.symm, if_neg hyz.symm]
    ring

lemma quad_restrict (Q : MvPolynomial (Fin 2) ℝ) (hQ : Q.totalDegree ≤ 2) (a d : Fin 2 → ℝ) :
    ∃ α β γ : ℝ, ∀ t : ℝ, MvPolynomial.eval (fun i => a i + t * d i) Q = α + β * t + γ * t ^ 2 := by
  let f : Fin 2 → Polynomial ℝ := fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (d i)
  have hf : ∀ i, (f i).natDegree ≤ 1 := by
    intro i; simp only [f]; compute_degree
  have hdeg := MvPolynomial.aeval_natDegree_le Q hQ f hf
  have hev : ∀ t, MvPolynomial.eval (fun i => a i + t * d i) Q = Polynomial.eval t (MvPolynomial.aeval f Q) := by
    intro t
    have h : (MvPolynomial.eval (fun i => a i + t * d i)) = (Polynomial.evalRingHom t).comp (MvPolynomial.aeval f : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp
      · change _ = Polynomial.eval t (MvPolynomial.aeval f (MvPolynomial.X i))
        rw [MvPolynomial.aeval_X, MvPolynomial.eval_X]
        simp [f]
        ring
    rw [h]; rfl
  refine ⟨(MvPolynomial.aeval f Q).coeff 0, (MvPolynomial.aeval f Q).coeff 1, (MvPolynomial.aeval f Q).coeff 2, fun t => ?_⟩
  rw [hev, Polynomial.eval_eq_sum_range' (n := 3) (by omega)]
  simp [Finset.sum_range_succ]

lemma line_eq {S : Set ℝ²} {k : ℕ} {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor k S)
    {a b : ℝ²} (hab : a ≠ b) (ha : a ∈ L) (hb : b ∈ L) : line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL
  have hle : line[ℝ, a, b] ≤ line[ℝ, p, q] := by
    rw [affineSpan_le]
    rintro x (rfl | rfl)
    · exact ha
    · exact hb
  have hdir : (line[ℝ, a, b]).direction = (line[ℝ, p, q]).direction := by
    refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) ?_
    rw [direction_affineSpan, vectorSpan_pair, direction_affineSpan, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hab), finrank_span_singleton (vsub_ne_zero.mpr hpq)]
  exact AffineSubspace.ext_of_direction_eq hdir ⟨a, left_mem_affineSpan_pair ℝ a b, ha⟩

lemma lines_fin (T : Finset ℝ²) : (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  apply (T.finite_toSet.image2 (fun p q => line[ℝ, p, q]) T.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

noncomputable def Ls (T : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) := (lines_fin T).toFinset

lemma mem_Ls {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} : L ∈ Ls T ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
  simp [Ls]

lemma card_on {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (· ∈ L)).card = 4 := by
  have hset : ((T.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext x; simp [and_comm]
  have hnc := hL.2
  rwa [← hset, Set.ncard_coe_finset] at hnc

lemma Ls_sq (T : Finset ℝ²) : (Ls T).card ≤ T.card ^ 2 := by
  have : Ls T ⊆ (T ×ˢ T).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2]) := by
    intro L hL
    obtain ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩ := mem_Ls.1 hL
    exact Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, rfl⟩
  calc _ ≤ _ := Finset.card_le_card this
    _ ≤ _ := Finset.card_image_le
    _ = _ := by rw [Finset.card_product, sq]

lemma Ls_erase (T : Finset ℝ²) (p : ℝ²) : (Ls T).card ≤ (Ls (T.erase p)).card + ((Ls T).filter (p ∈ ·)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := Ls T) (p ∈ ·), add_comm]
  gcongr
  intro L hL
  obtain ⟨h1, hp⟩ := mem_filter.1 hL
  have h1 := mem_Ls.1 h1
  have hcap : (L : Set ℝ²) ∩ ((T.erase p : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_erase, SetLike.mem_coe]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun e => hp (e ▸ h.1), h.2⟩⟩
  have hc := card_on h1
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.filter (· ∈ L)).card)
  rw [mem_filter] at ha hb
  refine mem_Ls.2 ⟨⟨a, ?_, b, ?_, hab, line_eq h1 hab ha.2 hb.2⟩, ?_⟩
  · exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => hp (e ▸ ha.2), ha.1⟩)
  · exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => hp (e ▸ hb.2), hb.1⟩)
  · rw [hcap]; exact h1.2

lemma rank_geom (T : Finset ℝ²) (k : ℕ) (hk : ∀ p ∈ T, k ≤ ((Ls T).filter (p ∈ ·)).card)
    (m : ℕ) (F : Fin m → ℝ² → ℝ)
    (hF : ∀ j, ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ Q : MvPolynomial (Fin 2) ℝ,
      Q.totalDegree ≤ 2 ∧ ∀ p ∈ T, p ∈ L → F j p = MvPolynomial.eval (fun i => p i) Q)
    (hlin : ∀ a : Fin m → ℝ, (∀ p ∈ T, ∑ j, a j * F j p = 0) → a = 0) :
    m * (k + 3) ≤ 3 * T.card := by
  obtain ⟨ι, iι, e, he⟩ : ∃ (ι : Type) (_ : Fintype ι) (e : ι ↪ ℝ²), univ.map e = T :=
    ⟨{i // i ∈ T}, inferInstance, Function.Embedding.subtype _, by ext i; simp⟩
  have hin : ∀ i, e i ∈ T := fun i => he ▸ Finset.mem_map_of_mem e (mem_univ i)
  have hcardι : Fintype.card ι = T.card := by rw [← he, Finset.card_map, Finset.card_univ]
  obtain ⟨Λ, iΛ, g, hg⟩ : ∃ (Λ : Type) (_ : Fintype Λ) (g : Λ ↪ AffineSubspace ℝ ℝ²), univ.map g = Ls T :=
    ⟨{i // i ∈ Ls T}, inferInstance, Function.Embedding.subtype _, by ext i; simp⟩
  have hgl : ∀ l, g l ∈ linesWithPointsFor 4 (T : Set ℝ²) := fun l => mem_Ls.1 (hg ▸ Finset.mem_map_of_mem g (mem_univ l))
  let s : Λ → Finset ι := fun l => univ.filter fun i => e i ∈ g l
  have hs : ∀ l, (s l).card = 4 := by
    intro l
    rw [← card_on (hgl l), ← Finset.card_map e]
    congr 1
    ext p
    simp only [s, Finset.mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hin i, hi⟩
    · rintro ⟨hp, hpl⟩
      rw [← he] at hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hp
      exact ⟨i, hpl, rfl⟩
  have hc : ∀ l, ∃ c : ι → ℝ, (∀ i ∈ s l, c i ≠ 0) ∧ ∀ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ 2 →
      ∑ i ∈ s l, c i * MvPolynomial.eval (fun j => e i j) Q = 0 := by
    intro l
    obtain ⟨⟨a, _, b, _, hab, hL⟩, _⟩ := hgl l
    have ht : ∀ i, ∃ t : ℝ, i ∈ s l → AffineMap.lineMap a b t = e i := by
      intro i
      by_cases hi : i ∈ s l
      · have hm : e i ∈ g l := (mem_filter.1 hi).2
        rw [← hL] at hm
        obtain ⟨t, h⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hm
        exact ⟨t, fun _ => h⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose t ht using ht
    obtain ⟨c, hc0, hc⟩ := dd (s l) (hs l) t (fun i hi j hj hij => e.injective (by
      rw [← ht i hi, ← ht j hj, hij]))
    refine ⟨c, hc0, fun Q hQ => ?_⟩
    obtain ⟨α, β, γ, hq⟩ := quad_restrict Q hQ (fun j => a j) (fun j => b j - a j)
    rw [← hc α β γ]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hq (t i)]
    congr 3
    ext j
    rw [← ht i hi, AffineMap.lineMap_apply]
    simp
    ring
  choose c hc0 hc using hc
  let f : Fin m → ι → ℝ := fun j i => F j (e i)
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have : a = 0 := hlin a fun p hp => by
      rw [← he] at hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hp
      have := congrFun ha i
      simpa [f, Finset.sum_apply] using this
    intro j; rw [this]; rfl
  have key := rank_bound (Submodule.span ℝ (Set.range f)) s c (fun l => (hs l).le) ?_ hc0 ?_ k ?_
  · rwa [finrank_span_eq_card hli, Fintype.card_fin, hcardι] at key
  · intro l l' hne
    by_contra h
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (not_le.1 h)
    have hi := Finset.mem_inter.1 hi
    have hj := Finset.mem_inter.1 hj
    have hij' : e i ≠ e j := fun h => hij (e.injective h)
    apply hne
    apply g.injective
    rw [← line_eq (hgl l) hij' (mem_filter.1 hi.1).2 (mem_filter.1 hj.1).2,
      ← line_eq (hgl l') hij' (mem_filter.1 hi.2).2 (mem_filter.1 hj.2).2]
  · intro l v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      obtain ⟨Q, hQ, hq⟩ := hF j _ (hgl l)
      rw [← hc l Q hQ]
      exact Finset.sum_congr rfl fun i hi => by rw [← hq (e i) (hin i) (mem_filter.1 hi).2]
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add, Finset.sum_add_distrib, hx, hy]
    | smul a x _ hx =>
      have : ∑ i ∈ s l, c l i * (a • x) i = a * ∑ i ∈ s l, c l i * x i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp; ring
      rw [this, hx, mul_zero]
  · intro i
    refine (hk (e i) (hin i)).trans ?_
    rw [← Finset.card_map g]
    refine Finset.card_le_card fun L hL => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hL
    rw [← hg] at h1
    obtain ⟨l, _, rfl⟩ := Finset.mem_map.1 h1
    exact Finset.mem_map_of_mem g (mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, h2⟩⟩)

theorem core (δ : ℝ) (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ ∀ S : Finset ℝ², 1 ≤ S.card →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    ∃ T : Finset ℝ², T ⊆ S ∧ η * (S.card : ℝ) ≤ T.card ∧
      (∀ p ∈ T, η * (T.card : ℝ) ≤ ((Ls T).filter (p ∈ ·)).card) := by
  refine ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, fun S hS hd => ?_⟩
  set η := min (δ / 2) 1
  have h0 : 0 < η := lt_min (by linarith) one_pos
  have h1 : η ≤ δ / 2 := min_le_left _ _
  have h2 : η ≤ 1 := min_le_right _ _
  obtain ⟨n, hnd⟩ : ∃ n : ℝ, n = (S.card : ℝ) := ⟨_, rfl⟩
  rw [← hnd] at hd ⊢
  have hn : 1 ≤ n := by rw [hnd]; exact_mod_cast hS
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image S.powerset (fun T => ((Ls T).card : ℝ) - δ / 2 * n * T.card) ⟨S, by simp⟩
  have hTS := Finset.mem_powerset.1 hT
  have hTn : (T.card : ℝ) ≤ n := by rw [hnd]; exact_mod_cast Finset.card_le_card hTS
  have hLs : ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) = (Ls S).card := by
    rw [Set.ncard_eq_toFinset_card _ (lines_fin S)]; rfl
  refine ⟨T, hTS, ?_, fun p hp => ?_⟩
  · have a1 := hmax S (by simp)
    have a2 : ((Ls T).card : ℝ) ≤ (T.card : ℝ) ^ 2 := by exact_mod_cast Ls_sq T
    have a3 : 0 ≤ δ / 2 * n * T.card := by positivity
    rw [hLs] at hd
    have a4 : δ / 2 * n ^ 2 ≤ (T.card : ℝ) ^ 2 := by
      simp only [← hnd] at a1
      nlinarith
    refine abs_le_of_sq_le_sq' (a := η * n) ?_ (Nat.cast_nonneg _) |>.2
    calc (η * n) ^ 2 = η * η * n ^ 2 := by ring
      _ ≤ δ / 2 * 1 * n ^ 2 := by gcongr
      _ ≤ _ := by linarith
  · have a1 := hmax (T.erase p) (Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hTS))
    have a2 : ((Ls T).card : ℝ) ≤ (Ls (T.erase p)).card + ((Ls T).filter (p ∈ ·)).card := by exact_mod_cast Ls_erase T p
    have a3 : (((T.erase p).card : ℕ) : ℝ) = T.card - 1 := by
      rw [Finset.card_erase_of_mem hp, Nat.cast_sub (Finset.card_pos.2 ⟨p, hp⟩)]; simp
    simp only [a3] at a1
    have a4 : η * (T.card : ℝ) ≤ δ / 2 * n := by gcongr
    linarith

end OMA101R20H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20.H1 := by
  intro δ hδ
  obtain ⟨η, hη, h⟩ := OMA101R20H1.core δ hδ
  refine ⟨η, hη, fun S hS _ hd => ?_⟩
  obtain ⟨T, hTS, hT, hdeg⟩ := h S hS hd
  refine ⟨T, hTS, hT, fun p hp => ⟨_, hdeg p hp, fun L hL => ?_⟩, fun m F hF hm => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hL
    exact ⟨h2, OMA101R20H1.mem_Ls.1 h1⟩
  · by_contra hno
    push Not at hno
    have hlin : ∀ a : Fin m → ℝ, (∀ p ∈ T, ∑ j, a j * F j p = 0) → a = 0 := by
      intro a ha
      by_contra hne
      obtain ⟨p, hp, hp'⟩ := hno a hne
      exact hp' (ha p hp)
    have key := OMA101R20H1.rank_geom T ⌈η * (T.card : ℝ)⌉₊ (fun p hp => Nat.ceil_le.2 (hdeg p hp)) m F hF hlin
    have key' : (m : ℝ) * (⌈η * (T.card : ℝ)⌉₊ + 3) ≤ 3 * T.card := by exact_mod_cast key
    have hc := Nat.le_ceil (η * (T.card : ℝ))
    have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
    have hS' : (1 : ℝ) ≤ S.card := by exact_mod_cast hS
    have hTpos : (0 : ℝ) < T.card := lt_of_lt_of_le (by positivity) hT
    rw [div_lt_iff₀ hη] at hm
    have := mul_le_mul_of_nonneg_left hc hm0.le
    nlinarith
