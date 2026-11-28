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
      (∀ L ∈ Lines, (S.filter (fun x => x ∈ L)).card = 4) ∧
      ∀ L ∈ Lines, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ L = line[ℝ, x, y] := by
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
  refine ⟨pairs.image f, ?_, ?_, ?_⟩
  · have := card_le_mul_card_image pairs 2 hfib
    linarith
  · intro L hL
    obtain ⟨pq, hpq, rfl⟩ := mem_image.mp hL
    exact hfour pq hpq
  · intro L hL
    obtain ⟨pq, hpq, rfl⟩ := mem_image.mp hL
    obtain ⟨h1, h2, -⟩ := hmemP pq hpq
    exact ⟨pq.1, h1, pq.2, h2, hne pq hpq, rfl⟩

/- ### (d) Generic projection to the plane -/

/-- The determinant of two vectors of `ℝ²`. -/
noncomputable def det2 (u w : ℝ²) : ℝ := u 0 * w 1 - u 1 * w 0

theorem not_collinear_of_det_ne (a b c : ℝ²) (h : det2 (b - a) (c - a) ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set ℝ²) := by
  intro hcol
  rw [collinear_iff_of_mem (p₀ := a) (by simp)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨s, hs⟩ := hv b (by simp)
  obtain ⟨t, ht⟩ := hv c (by simp)
  apply h
  have hb : b - a = s • v := by rw [hs, vadd_eq_add]; abel
  have hc : c - a = t • v := by rw [ht, vadd_eq_add]; abel
  rw [hb, hc]; simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring

/-- The projection `x ↦ (f x, g x)` to the plane. -/
noncomputable def proj (f g : Module.Dual ℝ V) (x : V) : ℝ² := WithLp.toLp 2 ![f x, g x]

@[simp] theorem proj_zero (f g : Module.Dual ℝ V) (x : V) : proj f g x 0 = f x := rfl
@[simp] theorem proj_one (f g : Module.Dual ℝ V) (x : V) : proj f g x 1 = g x := rfl

theorem proj_lineMap (f g : Module.Dual ℝ V) (a b : V) (t : ℝ) :
    proj f g (AffineMap.lineMap a b t) = AffineMap.lineMap (proj f g a) (proj f g b) t := by
  ext i
  fin_cases i <;>
    simp [AffineMap.lineMap_apply_module, map_add, map_smul, proj] <;> ring

theorem collinear_of_triples {A : Set V} {a b : V} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (h : ∀ c ∈ A, Collinear ℝ ({a, b, c} : Set V)) : Collinear ℝ A := by
  rw [collinear_iff_of_mem ha]
  refine ⟨b - a, fun c hc => ?_⟩
  have hmem : c ∈ line[ℝ, a, b] :=
    (h c hc).mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab
  obtain ⟨r, hr⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp hmem
  refine ⟨r, ?_⟩
  rw [← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]

open scoped Classical in
/-- A generic projection is injective on `S` and keeps non-collinear triples non-collinear. -/
theorem exists_good_proj (S : Finset V) :
    ∃ f g : Module.Dual ℝ V, Set.InjOn (proj f g) S ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ Collinear ℝ ({x, y, z} : Set V) →
        ¬ Collinear ℝ ({proj f g x, proj f g y, proj f g z} : Set ℝ²) := by
  set D := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun p : D => p.1.1 - p.1.2) (fun p => sub_ne_zero.mpr (Finset.mem_filter.mp p.2).2)
  have hfne : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f (x - y) ≠ 0 := fun x hx y hy hxy =>
    hf ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩⟩
  set Tr := (S ×ˢ S ×ˢ S).filter (fun t => ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set V))
  have hw : ∀ t : Tr, f (t.1.2.1 - t.1.1) • (t.1.2.2 - t.1.1) -
      f (t.1.2.2 - t.1.1) • (t.1.2.1 - t.1.1) ≠ 0 := by
    rintro ⟨⟨x, y, z⟩, ht⟩ h0
    obtain ⟨hmem, hnc⟩ := Finset.mem_filter.mp ht
    simp only [Finset.mem_product] at hmem
    obtain ⟨hx, hy, hz⟩ := hmem
    have hxy : x ≠ y := by
      rintro rfl; apply hnc
      simpa using collinear_pair ℝ x z
    have hu : f (y - x) ≠ 0 := hfne y hy x hx hxy.symm
    apply hnc
    have hzline : z ∈ line[ℝ, x, y] := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨f (z - x) / f (y - x), ?_⟩
      rw [AffineMap.lineMap_apply_module']
      have : z - x = (f (z - x) / f (y - x)) • (y - x) := by
        have h1 : f (y - x) • (z - x) = f (z - x) • (y - x) := sub_eq_zero.mp h0
        rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hu, one_smul]
      rw [← this]; abel
    have := collinear_insert_of_mem_affineSpan_pair hzline
    convert this using 1
    ext w; simp; tauto
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) _ hw
  refine ⟨f, g, ?_, ?_⟩
  · intro x hx y hy hxy
    by_contra hne
    apply hfne x hx y hy hne
    have := congrArg (fun v : ℝ² => v 0) hxy
    simp only [proj_zero] at this
    rw [map_sub, this, sub_self]
  · intro x hx y hy z hz hnc
    apply not_collinear_of_det_ne
    have ht : ((x, y, z) : V × V × V) ∈ Tr :=
      Finset.mem_filter.mpr ⟨by simp [hx, hy, hz], hnc⟩
    have := hg ⟨(x, y, z), ht⟩
    simp only [map_sub, map_smul, smul_eq_mul] at this
    simp only [det2, PiLp.sub_apply, proj_zero, proj_one]
    convert this using 1; ring

lemma four_lines_finite_plane (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

open scoped Classical in
/-- (d) Transfer to the plane: a set in `V` with no five collinear points and a family of lines
through pairs of its points, each meeting it in exactly four points, projects to a planar set of
the same size with no five collinear points and at least as many four-point lines. -/
theorem planar_transfer (S : Finset V) (hS5 : NonCollinearFor 5 (S : Set V))
    (Lines : Finset (AffineSubspace ℝ V))
    (hL4 : ∀ L ∈ Lines, (S.filter (fun x => x ∈ L)).card = 4)
    (hLf : ∀ L ∈ Lines, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ L = line[ℝ, x, y]) :
    ∃ S₂ : Finset ℝ², S₂.card = S.card ∧ NonCollinearFor 5 (S₂ : Set ℝ²) ∧
      Lines.card ≤ (linesWithPointsFor 4 (S₂ : Set ℝ²)).ncard := by
  obtain ⟨f, g, hinj, hpres⟩ := exists_good_proj S
  set π := proj f g with hπ
  have hrefl : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, Collinear ℝ ({π x, π y, π z} : Set ℝ²) →
      Collinear ℝ ({x, y, z} : Set V) := fun x hx y hy z hz h =>
    by_contra fun hc => hpres x hx y hy z hz hc h
  refine ⟨S.image π, Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro B hB hBfin hB5 hBcol
    set A : Set V := {x | x ∈ S ∧ π x ∈ B}
    have hAS : A ⊆ S := fun x hx => hx.1
    have hAfin : A.Finite := S.finite_toSet.subset hAS
    have himg : π '' A = B := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact hx.2
      · intro hy
        have hy' := hB hy
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy'
        obtain ⟨x, hx, rfl⟩ := hy'
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    have hA5 : A.ncard = 5 := by
      rw [← hB5, ← himg, (hinj.mono hAS).ncard_image]
    apply hS5 A hAS hAfin hA5
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard hAfin).mp (by omega)
    refine collinear_of_triples ha hb hab (fun c hc => hrefl a ha.1 b hb.1 c hc.1 ?_)
    refine hBcol.subset ?_
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    exacts [ha.2, hb.2, hc.2]
  · let Φ : AffineSubspace ℝ V → AffineSubspace ℝ ℝ² := fun L =>
      if h : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ L = line[ℝ, x, y] then
        line[ℝ, π h.choose, π h.choose_spec.2.choose] else ⊥
    have hspec : ∀ L ∈ Lines, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ L = line[ℝ, x, y] ∧
        Φ L = line[ℝ, π x, π y] := by
      intro L hL
      have h := hLf L hL
      refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2.choose,
        h.choose_spec.2.choose_spec.1, h.choose_spec.2.choose_spec.2.1,
        h.choose_spec.2.choose_spec.2.2, ?_⟩
      simp only [Φ, dif_pos h]
    have hkey : ∀ L ∈ Lines, ∀ s ∈ S, π s ∈ Φ L ↔ s ∈ L := by
      intro L hL s hs
      obtain ⟨x, hx, y, hy, hxy, hLe, hΦ⟩ := hspec L hL
      rw [hΦ, hLe]
      constructor
      · intro hm
        have hc := hrefl s hs x hx y hy (collinear_insert_of_mem_affineSpan_pair hm)
        exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxy
      · intro hm
        obtain ⟨r, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp hm
        rw [hπ, proj_lineMap]
        exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    have hmemΦ : ∀ L ∈ Lines, Φ L ∈ linesWithPointsFor 4 ((S.image π : Finset ℝ²) : Set ℝ²) := by
      intro L hL
      obtain ⟨x, hx, y, hy, hxy, hLe, hΦ⟩ := hspec L hL
      refine ⟨⟨π x, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx), π y,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy), fun h => hxy (hinj hx hy h), hΦ.symm⟩, ?_⟩
      have hset : (Φ L : Set ℝ²) ∩ ((S.image π : Finset ℝ²) : Set ℝ²) =
          π '' ((S.filter (fun x => x ∈ L) : Finset V) : Set V) := by
        ext w
        simp only [Set.mem_inter_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe,
          Finset.coe_filter, Set.mem_ofPred_eq, SetLike.mem_coe]
        constructor
        · rintro ⟨hw, s, hs, rfl⟩
          exact ⟨s, ⟨hs, (hkey L hL s hs).mp hw⟩, rfl⟩
        · rintro ⟨s, ⟨hs, hsL⟩, rfl⟩
          exact ⟨(hkey L hL s hs).mpr hsL, s, hs, rfl⟩
      rw [hset, (hinj.mono (by
        intro z hz; exact (Finset.mem_filter.mp hz).1)).ncard_image, Set.ncard_coe_finset, hL4 L hL]
    have hΦinj : Set.InjOn Φ (Lines : Set (AffineSubspace ℝ V)) := by
      intro L₁ h₁ L₂ h₂ he
      obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁, hL₁, -⟩ := hspec L₁ h₁
      obtain ⟨x₂, hx₂, y₂, hy₂, hxy₂, hL₂, -⟩ := hspec L₂ h₂
      have m₁ : x₁ ∈ L₂ := (hkey L₂ h₂ x₁ hx₁).mp (he ▸ (hkey L₁ h₁ x₁ hx₁).mpr
        (hL₁ ▸ left_mem_affineSpan_pair ℝ _ _))
      have m₂ : y₁ ∈ L₂ := (hkey L₂ h₂ y₁ hy₁).mp (he ▸ (hkey L₁ h₁ y₁ hy₁).mpr
        (hL₁ ▸ right_mem_affineSpan_pair ℝ _ _))
      rw [hL₁]
      rw [hL₂] at m₁ m₂ ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne m₁ m₂ hxy₁
    have hsub : ((Lines.image Φ : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) ⊆
        linesWithPointsFor 4 ((S.image π : Finset ℝ²) : Set ℝ²) := by
      intro M hM
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hM
      obtain ⟨L, hL, rfl⟩ := hM
      exact hmemΦ L hL
    calc Lines.card = (Lines.image Φ).card := (Finset.card_image_of_injOn hΦinj).symm
      _ = ((Lines.image Φ : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)).ncard :=
          (Set.ncard_coe_finset _).symm
      _ ≤ _ := Set.ncard_le_ncard hsub (four_lines_finite_plane _)

open scoped Classical in
/-- Solymosi–Stojaković in the plane, up to the final count: a finite set on two concentric
spheres closed under `p, q ↦ 2p - q` projects to a planar set of the same size with no five
collinear points and at least half as many four-point lines as there are ordered pairs at
distance `ℓ` on the inner sphere. -/
theorem sphere_construction_planar (S : Finset V) (r ℓ : ℝ) (hr : 0 < r) (hℓ : 0 < ℓ)
    (hS : ∀ x ∈ S, ‖x‖ = r ∨ ‖x‖ = √(r ^ 2 + 2 * ℓ ^ 2))
    (hclosed : ∀ p ∈ S, ∀ q ∈ S, ‖p‖ = r → ‖q‖ = r → ‖q - p‖ = ℓ → (2 : ℝ) • p - q ∈ S) :
    ∃ S₂ : Finset ℝ², S₂.card = S.card ∧ NonCollinearFor 5 (S₂ : Set ℝ²) ∧
      ((S ×ˢ S).filter (fun pq => ‖pq.1‖ = r ∧ ‖pq.2‖ = r ∧ ‖pq.2 - pq.1‖ = ℓ)).card ≤
        2 * (linesWithPointsFor 4 (S₂ : Set ℝ²)).ncard := by
  obtain ⟨Lines, hcount, h4, hf⟩ := four_point_lines_lower S r ℓ hr hℓ hS hclosed
  have h5 : NonCollinearFor 5 (S : Set V) := two_spheres_nonCollinearFor (0 : V) r
    (√(r ^ 2 + 2 * ℓ ^ 2)) (by
      intro x hx
      rcases hS x hx with h | h
      · exact Or.inl (by simpa [Metric.mem_sphere, dist_eq_norm] using h)
      · exact Or.inr (by simpa [Metric.mem_sphere, dist_eq_norm] using h))
  obtain ⟨S₂, hc, hS₂, hL⟩ := planar_transfer S h5 Lines h4 hf
  exact ⟨S₂, hc, hS₂, hcount.trans (by omega)⟩

/- ### (c') The lattice instance -/

/-- Integer points of `ℝ^d` in the box `[-R, R]^d`. -/
noncomputable def latticeBox (d R : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(R : ℤ)) R).image
    (fun z => WithLp.toLp 2 (fun i => (z i : ℝ)))

open scoped Classical in
/-- The Solymosi–Stojaković set: lattice points of the box on the spheres of radius `r` and
`√(r² + 2ℓ²)`. -/
noncomputable def sphereLattice (d R : ℕ) (r ℓ : ℝ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (latticeBox d R).filter (fun x => ‖x‖ = r ∨ ‖x‖ = √(r ^ 2 + 2 * ℓ ^ 2))

theorem mem_latticeBox {d R : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ latticeBox d R ↔ ∃ z : Fin d → ℤ, (∀ i, -(R : ℤ) ≤ z i ∧ z i ≤ R) ∧
      x = WithLp.toLp 2 (fun i => (z i : ℝ)) := by
  simp only [latticeBox, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩

open scoped Classical in
theorem sphereLattice_closed (d R : ℕ) (r ℓ : ℝ) (hR : √(r ^ 2 + 2 * ℓ ^ 2) ≤ R) :
    ∀ p ∈ sphereLattice d R r ℓ, ∀ q ∈ sphereLattice d R r ℓ, ‖p‖ = r → ‖q‖ = r →
      ‖q - p‖ = ℓ → (2 : ℝ) • p - q ∈ sphereLattice d R r ℓ := by
  intro p hp q hq hpn hqn hpq
  obtain ⟨hpB, -⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqB, -⟩ := Finset.mem_filter.mp hq
  obtain ⟨zp, -, rfl⟩ := mem_latticeBox.mp hpB
  obtain ⟨zq, -, rfl⟩ := mem_latticeBox.mp hqB
  set w := (2 : ℝ) • (WithLp.toLp 2 (fun i => (zp i : ℝ)) : EuclideanSpace ℝ (Fin d)) -
    WithLp.toLp 2 (fun i => (zq i : ℝ))
  have hsq := outer_norm_sq _ _ r ℓ hpn hqn hpq
  have hw : ‖w‖ = √(r ^ 2 + 2 * ℓ ^ 2) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hcoord : ∀ i, w i = ((2 * zp i - zq i : ℤ) : ℝ) := by
    intro i; simp [w]
  apply Finset.mem_filter.mpr
  refine ⟨mem_latticeBox.mpr ⟨fun i => 2 * zp i - zq i, fun i => ?_, ?_⟩, Or.inr hw⟩
  · have h1 : ‖w i‖ ≤ ‖w‖ := PiLp.norm_apply_le w i
    rw [hcoord i, Real.norm_eq_abs, hw] at h1
    have h2 : |((2 * zp i - zq i : ℤ) : ℝ)| ≤ (R : ℝ) := h1.trans hR
    rw [← Int.cast_abs] at h2
    have h3 : |2 * zp i - zq i| ≤ (R : ℤ) := by exact_mod_cast h2
    exact ⟨by linarith [neg_abs_le (2 * zp i - zq i)], by linarith [le_abs_self (2 * zp i - zq i)]⟩
  · ext i; rw [hcoord i]

open scoped Classical in
/-- **Kernel-checked Solymosi–Stojaković construction (up to the final count).** For every
dimension `d`, radius data `r, ℓ > 0` and box size `R ≥ √(r² + 2ℓ²)`, there is a planar set with
exactly as many points as the lattice set on the two spheres, no five collinear points, and at
least half as many four-point lines as there are ordered pairs of lattice points at distance `ℓ`
on the sphere of radius `r`. -/
theorem lattice_construction_planar (d R : ℕ) (r ℓ : ℝ) (hr : 0 < r) (hℓ : 0 < ℓ)
    (hR : √(r ^ 2 + 2 * ℓ ^ 2) ≤ R) :
    ∃ S₂ : Finset ℝ², S₂.card = (sphereLattice d R r ℓ).card ∧ NonCollinearFor 5 (S₂ : Set ℝ²) ∧
      ((sphereLattice d R r ℓ ×ˢ sphereLattice d R r ℓ).filter
        (fun pq => ‖pq.1‖ = r ∧ ‖pq.2‖ = r ∧ ‖pq.2 - pq.1‖ = ℓ)).card ≤
        2 * (linesWithPointsFor 4 (S₂ : Set ℝ²)).ncard :=
  sphere_construction_planar _ r ℓ hr hℓ (fun x hx => (Finset.mem_filter.mp hx).2)
    (sphereLattice_closed d R r ℓ hR)

end OMA.Erdos101Spheres
