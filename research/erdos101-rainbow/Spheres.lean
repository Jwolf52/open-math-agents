import FormalConjectures.ErdosProblems.«101»

/-! Solymosi–Stojaković lower-bound construction for Erdős 101, pieces (a)–(c). -/

namespace OMA.Erdos101Spheres

open EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- (a) A sphere contains no three distinct collinear points. -/
theorem sphere_no_three_collinear (c : P) (r : ℝ) {x y z : P}
    (hx : x ∈ Metric.sphere c r) (hy : y ∈ Metric.sphere c r) (hz : z ∈ Metric.sphere c r)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ Collinear ℝ ({x, y, z} : Set P) := by
  intro hcol
  rw [Metric.mem_sphere] at hx hy hz
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · have := (Sbtw.dist_lt_max_dist c ⟨h, hxy.symm, hyz⟩)
    rw [hx, hy, hz, max_self] at this; exact lt_irrefl _ this
  · have := (Sbtw.dist_lt_max_dist c ⟨h, hyz.symm, hxz.symm⟩)
    rw [hx, hy, hz, max_self] at this; exact lt_irrefl _ this
  · have := (Sbtw.dist_lt_max_dist c ⟨h, hxz, hxy⟩)
    rw [hx, hy, hz, max_self] at this; exact lt_irrefl _ this

/-- A finite set of at least three points on a sphere is not collinear. -/
theorem sphere_finite_not_collinear (c : P) (r : ℝ) {A : Set P} (hA : A ⊆ Metric.sphere c r)
    (hfin : A.Finite) (h3 : 3 ≤ A.ncard) : ¬ Collinear ℝ A := by
  intro hcol
  obtain ⟨x, hxA, y, hyA, z, hzA, hxy, hxz, hyz⟩ := (Set.two_lt_ncard hfin).mp (by omega)
  exact sphere_no_three_collinear c r (hA hxA) (hA hyA) (hA hzA) hxy hxz hyz
    (hcol.subset (by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl <;> assumption))

/-- (b) A union of two spheres (same centre) has no five collinear points. -/
theorem two_spheres_nonCollinearFor (c : P) (r₁ r₂ : ℝ) {S : Set P}
    (hS : S ⊆ Metric.sphere c r₁ ∪ Metric.sphere c r₂) : NonCollinearFor 5 S := by
  intro A hAS hfin h5 hcol
  set A₁ := A ∩ Metric.sphere c r₁
  set A₂ := A ∩ Metric.sphere c r₂
  have hcover : A ⊆ A₁ ∪ A₂ := by
    intro x hx
    rcases hS (hAS hx) with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hle : A.ncard ≤ A₁.ncard + A₂.ncard :=
    (Set.ncard_le_ncard hcover (hfin.subset (Set.union_subset Set.inter_subset_left
      Set.inter_subset_left))).trans (Set.ncard_union_le _ _)
  have hf₁ : A₁.Finite := hfin.subset Set.inter_subset_left
  have hf₂ : A₂.Finite := hfin.subset Set.inter_subset_left
  by_cases h₁ : 3 ≤ A₁.ncard
  · exact sphere_finite_not_collinear c r₁ Set.inter_subset_right hf₁ h₁
      (hcol.subset Set.inter_subset_left)
  · exact sphere_finite_not_collinear c r₂ Set.inter_subset_right hf₂ (by change 3 ≤ A₂.ncard; omega)
      (hcol.subset Set.inter_subset_left)

/-- A line meets a sphere in at most two points of any finite set. -/
theorem line_sphere_card_le_two (c : P) (r : ℝ) (a b : P) (A : Finset P)
    (hA : ∀ x ∈ A, x ∈ line[ℝ, a, b] ∧ x ∈ Metric.sphere c r) : A.card ≤ 2 := by
  by_contra h
  obtain ⟨x, hxA, y, hyA, z, hzA, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp (show 2 < A.card by omega)
  exact sphere_no_three_collinear c r (hA x hxA).2 (hA y hyA).2 (hA z hzA).2 hxy hxz hyz
    (collinear_triple_of_mem_affineSpan_pair (hA x hxA).1 (hA y hyA).1 (hA z hzA).1)

/-- (c1) The outer points of the 4-term progression lie on the second sphere. -/
theorem outer_norm_sq (p q : V) (r ℓ : ℝ) (hp : ‖p‖ = r) (hq : ‖q‖ = r) (hpq : ‖q - p‖ = ℓ) :
    ‖(2 : ℝ) • p - q‖ ^ 2 = r ^ 2 + 2 * ℓ ^ 2 := by
  have h1 := norm_sub_sq_real ((2 : ℝ) • p) q
  have h2 := norm_sub_sq_real q p
  rw [norm_smul, inner_smul_left] at h1
  simp only [Real.norm_two, conj_trivial] at h1
  rw [hpq, hp, hq] at h2
  rw [h1, hp, hq, real_inner_comm q p] at *
  nlinarith [h2]

/-- Points `p + t • v` with distinct parameters are distinct when `v ≠ 0`. -/
theorem param_ne (p v : V) (hv : v ≠ 0) {s t : ℝ} (hst : s ≠ t) : p + s • v ≠ p + t • v := by
  intro h
  have : (s - t) • v = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel h)
  exact hst (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv))

open Finset in
open scoped Classical in
/-- (c) Lower bound in any real inner product space: lines through pairs at distance `ℓ` on
the sphere of radius `r` meet `S` in exactly four points, and at most two ordered pairs give
the same line. -/
theorem four_point_lines_lower (S : Finset V) (r ℓ : ℝ) (hr : 0 < r) (hℓ : 0 < ℓ)
    (hS : ∀ x ∈ S, ‖x‖ = r ∨ ‖x‖ = √(r ^ 2 + 2 * ℓ ^ 2))
    (hclosed : ∀ p ∈ S, ∀ q ∈ S, ‖p‖ = r → ‖q‖ = r → ‖q - p‖ = ℓ → (2 : ℝ) • p - q ∈ S) :
    ∃ Lines : Finset (AffineSubspace ℝ V),
      ((S ×ˢ S).filter (fun pq => ‖pq.1‖ = r ∧ ‖pq.2‖ = r ∧ ‖pq.2 - pq.1‖ = ℓ)).card ≤
        2 * Lines.card ∧
      ∀ L ∈ Lines, (S.filter (fun x => x ∈ L)).card = 4 := by
  set pairs := (S ×ˢ S).filter (fun pq => ‖pq.1‖ = r ∧ ‖pq.2‖ = r ∧ ‖pq.2 - pq.1‖ = ℓ)
  set f : V × V → AffineSubspace ℝ V := fun pq => line[ℝ, pq.1, pq.2]
  have hsph : ∀ {x : V} {ρ : ℝ}, ‖x‖ = ρ → x ∈ Metric.sphere (0 : V) ρ := fun h => by
    simpa [Metric.mem_sphere, dist_eq_norm] using h
  have hmemP : ∀ pq ∈ pairs, pq.1 ∈ S ∧ pq.2 ∈ S ∧ ‖pq.1‖ = r ∧ ‖pq.2‖ = r ∧ ‖pq.2 - pq.1‖ = ℓ := by
    intro pq h
    obtain ⟨h1, h2⟩ := mem_filter.mp h
    exact ⟨(mem_product.mp h1).1, (mem_product.mp h1).2, h2⟩
  have hne : ∀ pq ∈ pairs, pq.1 ≠ pq.2 := by
    intro pq h heq
    obtain ⟨-, -, -, -, h5⟩ := hmemP pq h
    rw [heq, sub_self, norm_zero] at h5; linarith
  have hfour_le : ∀ pq ∈ pairs, (S.filter (fun x => x ∈ f pq)).card ≤ 4 := by
    intro pq h
    have hsplit : S.filter (fun x => x ∈ f pq) ⊆
        (S.filter (fun x => x ∈ f pq ∧ ‖x‖ = r)) ∪
          (S.filter (fun x => x ∈ f pq ∧ ‖x‖ = √(r ^ 2 + 2 * ℓ ^ 2))) := by
      intro x hx
      obtain ⟨hxS, hxL⟩ := mem_filter.mp hx
      rcases hS x hxS with h' | h'
      · exact mem_union_left _ (mem_filter.mpr ⟨hxS, hxL, h'⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hxS, hxL, h'⟩)
    have c1 := line_sphere_card_le_two (0 : V) r pq.1 pq.2
      (S.filter (fun x => x ∈ f pq ∧ ‖x‖ = r)) (fun x hx => by
        obtain ⟨-, hL, hn⟩ := mem_filter.mp hx; exact ⟨hL, hsph hn⟩)
    have c2 := line_sphere_card_le_two (0 : V) (√(r ^ 2 + 2 * ℓ ^ 2)) pq.1 pq.2
      (S.filter (fun x => x ∈ f pq ∧ ‖x‖ = √(r ^ 2 + 2 * ℓ ^ 2))) (fun x hx => by
        obtain ⟨-, hL, hn⟩ := mem_filter.mp hx; exact ⟨hL, hsph hn⟩)
    exact (card_le_card hsplit).trans ((card_union_le _ _).trans (by omega))
  have hfour : ∀ pq ∈ pairs, (S.filter (fun x => x ∈ f pq)).card = 4 := by
    intro pq h
    obtain ⟨hpS, hqS, hp, hq, hpq⟩ := hmemP pq h
    have hpq' : ‖pq.1 - pq.2‖ = ℓ := by rw [norm_sub_rev]; exact hpq
    have hA := hclosed pq.1 hpS pq.2 hqS hp hq hpq
    have hB := hclosed pq.2 hqS pq.1 hpS hq hp hpq'
    set v := pq.2 - pq.1 with hvdef
    have hv : v ≠ 0 := sub_ne_zero.mpr (hne pq h).symm
    have eA : (2 : ℝ) • pq.1 - pq.2 = pq.1 + (-1 : ℝ) • v := by rw [hvdef]; module
    have eP : pq.1 = pq.1 + (0 : ℝ) • v := by simp
    have eQ : pq.2 = pq.1 + (1 : ℝ) • v := by rw [hvdef]; module
    have eB : (2 : ℝ) • pq.2 - pq.1 = pq.1 + (2 : ℝ) • v := by rw [hvdef]; module
    have onL : ∀ t : ℝ, pq.1 + t • v ∈ f pq := by
      intro t
      have := AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) t pq.1 pq.2
      rw [AffineMap.lineMap_apply_module'] at this
      convert this using 1
      rw [hvdef]; module
    have hsub : ({pq.1 + (-1 : ℝ) • v, pq.1 + (0 : ℝ) • v, pq.1 + (1 : ℝ) • v,
        pq.1 + (2 : ℝ) • v} : Finset V) ⊆ S.filter (fun x => x ∈ f pq) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      apply mem_filter.mpr
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨eA ▸ hA, onL _⟩
      · exact ⟨eP ▸ hpS, onL _⟩
      · exact ⟨eQ ▸ hqS, onL _⟩
      · exact ⟨eB ▸ hB, onL _⟩
    have hd : ({pq.1 + (-1 : ℝ) • v, pq.1 + (0 : ℝ) • v, pq.1 + (1 : ℝ) • v,
        pq.1 + (2 : ℝ) • v} : Finset V).card = 4 := by
      have n := fun (s t : ℝ) (hst : s ≠ t) => param_ne pq.1 v hv hst
      rw [card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨n _ _ (by norm_num), n _ _ (by norm_num), n _ _ (by norm_num)⟩),
        card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨n _ _ (by norm_num), n _ _ (by norm_num)⟩),
        card_insert_of_notMem (by
            simp only [mem_singleton]; exact n _ _ (by norm_num)), card_singleton]
    have := card_le_card hsub
    have := hfour_le pq h
    omega
  have hfib : ∀ L ∈ pairs.image f, (pairs.filter (fun pq => f pq = L)).card ≤ 2 := by
    intro L hL
    obtain ⟨pq0, hpq0, rfl⟩ := mem_image.mp hL
    obtain ⟨-, -, hp0, hq0, -⟩ := hmemP pq0 hpq0
    have hn0 := hne pq0 hpq0
    have hin : ∀ pq ∈ pairs.filter (fun pq => f pq = f pq0),
        pq = pq0 ∨ pq = (pq0.2, pq0.1) := by
      intro pq hpq
      obtain ⟨hpqP, hfeq⟩ := mem_filter.mp hpq
      obtain ⟨-, -, hp, hq, -⟩ := hmemP pq hpqP
      have hn := hne pq hpqP
      have m1 : pq.1 ∈ f pq0 := hfeq ▸ left_mem_affineSpan_pair ℝ _ _
      have m2 : pq.2 ∈ f pq0 := hfeq ▸ right_mem_affineSpan_pair ℝ _ _
      set X : Finset V := {pq0.1, pq0.2, pq.1, pq.2}
      have hX := line_sphere_card_le_two (0 : V) r pq0.1 pq0.2 X (by
        intro x hx
        simp only [X, mem_insert, mem_singleton] at hx
        rcases hx with h | h | h | h <;> subst h
        · exact ⟨left_mem_affineSpan_pair ℝ _ _, hsph hp0⟩
        · exact ⟨right_mem_affineSpan_pair ℝ _ _, hsph hq0⟩
        · exact ⟨m1, hsph hp⟩
        · exact ⟨m2, hsph hq⟩)
      have hsub : ({pq0.1, pq0.2} : Finset V) ⊆ X := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; simp only [X, mem_insert, mem_singleton]
        tauto
      have heq := eq_of_subset_of_card_le hsub (hX.trans (card_pair hn0).ge)
      have h1 : pq.1 ∈ ({pq0.1, pq0.2} : Finset V) := heq ▸ (by simp [X])
      have h2 : pq.2 ∈ ({pq0.1, pq0.2} : Finset V) := heq ▸ (by simp [X])
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hn
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
      · exact absurd (h1.trans h2.symm) hn
    have hsub2 : pairs.filter (fun pq => f pq = f pq0) ⊆ {pq0, (pq0.2, pq0.1)} := by
      intro pq hpq
      rcases hin pq hpq with h | h <;> simp [h]
    exact (card_le_card hsub2).trans card_le_two
  refine ⟨pairs.image f, ?_, ?_⟩
  · have := card_le_mul_card_image pairs 2 hfib
    linarith
  · intro L hL
    obtain ⟨pq, hpq, rfl⟩ := mem_image.mp hL
    exact hfour pq hpq

end OMA.Erdos101Spheres
