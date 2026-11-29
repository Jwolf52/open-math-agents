import OMAReductions.R_Erdos101_erdos_101_R5

/-!
# The focal-triangle core of `Erdos101.erdos_101.R5` admits no power saving

`focal_core_sharp`: for every `k ≥ 2` and `N` there is a five-free `V` with `|V| ≥ N` and a
configuration `(W, q1, q2, q3)` satisfying every hypothesis of `R5.H2` at parameter
`η ≥ |V|^(-6/(2k-1)) / 3`, yet `|W| ≥ 3 η |V|`. So `R5.H2` cannot be proved by any argument that
also gives `|W| < η |V|` for `η ≥ |V|^(-α)`, `α > 0` (e.g. Szemerédi–Trotter-type incidence bounds).

Chain: Solymosi–Stojaković sets (`t₄ ≥ n^(2-1/k)`, section 1) → `min_degree_core` of `R5` →
explicit R5.H1 extraction (`η = 8τ³`, proof of PR #46037, section 2) → packaging (section 3).
-/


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

/- ### (e1) Counting by pigeonhole on an integer box -/

namespace OMA.Erdos101Spheres

open EuclideanGeometry

/-- Integer vectors embedded in `ℝ^d`. -/
noncomputable def emb {d : ℕ} (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (z i : ℝ))

/-- Squared Euclidean norm of an integer vector, as a natural number. -/
def sqN {d : ℕ} (z : Fin d → ℤ) : ℕ := ∑ i, (z i).natAbs ^ 2

theorem emb_injective {d : ℕ} : Function.Injective (@emb d) := by
  intro a b h
  funext i
  have := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i) h
  simp only [emb, PiLp.toLp_apply] at this
  exact_mod_cast this

theorem norm_emb {d : ℕ} (z : Fin d → ℤ) : ‖emb z‖ = √(sqN z : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [emb, PiLp.toLp_apply, Real.norm_eq_abs, sqN, Nat.cast_sum, Nat.cast_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [sq_abs, Nat.cast_natAbs, Int.cast_abs, sq_abs]

theorem emb_sub {d : ℕ} (p q : Fin d → ℤ) : emb q - emb p = emb (q - p) := by
  ext i; simp [emb]

theorem emb_outer {d : ℕ} (p q : Fin d → ℤ) : (2 : ℝ) • emb p - emb q = emb (2 • p - q) := by
  ext i; simp [emb]

theorem sqN_eq_zero {d : ℕ} {z : Fin d → ℤ} (h : sqN z = 0) : z = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
  simpa using this

theorem sqN_le {d m : ℕ} {z : Fin d → ℤ} (h : ∀ i, (z i).natAbs ≤ m) : sqN z ≤ d * m ^ 2 := by
  unfold sqN
  calc ∑ i, (z i).natAbs ^ 2 ≤ ∑ _i : Fin d, m ^ 2 :=
        Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left (h i) 2)
    _ = d * m ^ 2 := by simp

open scoped Classical in
/-- **(e1)** For a box of side `m` in dimension `d`, a planar set with no five collinear points,
at most `m^d + (3m+1)^d` points, at least `m^d/(dm²+1)` of them on the chosen sphere, and at least
`a(a-1)/(dm²)/2` four-point lines. -/
theorem count_construction (d m : ℕ) (hm : 1 ≤ m) (h2 : 2 * (d * m ^ 2 + 1) ≤ m ^ d) :
    ∃ S₂ : Finset ℝ², ∃ a P : ℕ, NonCollinearFor 5 (S₂ : Set ℝ²) ∧
      S₂.card ≤ m ^ d + (3 * m + 1) ^ d ∧ a ≤ S₂.card ∧ m ^ d / (d * m ^ 2 + 1) ≤ a ∧
      a * (a - 1) / (d * m ^ 2) ≤ P ∧ P ≤ 2 * (linesWithPointsFor 4 (S₂ : Set ℝ²)).ncard := by
  set B : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ => Finset.Ico (0 : ℤ) m) with hB
  have hBcard : B.card = m ^ d := by
    rw [hB, Fintype.card_piFinset]; simp
  have hBmem : ∀ z ∈ B, ∀ i, 0 ≤ z i ∧ z i < m := by
    intro z hz i
    have := Fintype.mem_piFinset.mp hz i
    simpa using this
  -- first pigeonhole: a sphere slice
  have hmaps : ∀ z ∈ B, sqN z ∈ Finset.range (d * m ^ 2 + 1) := by
    intro z hz
    apply Finset.mem_range.mpr
    have := sqN_le (d := d) (m := m) (z := z) (fun i => by
      have := hBmem z hz i; omega)
    omega
  obtain ⟨s, -, hs⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps
    Finset.nonempty_range_add_one (by
      rw [Finset.card_range, hBcard]; exact Nat.mul_div_le _ _)
  set A := B.filter (fun z => sqN z = s) with hA
  set a := A.card with ha
  have ha2 : 2 ≤ a := by
    have : 2 ≤ m ^ d / (d * m ^ 2 + 1) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
    omega
  have hs1 : 1 ≤ s := by
    by_contra h0
    have hsub : A ⊆ {0} := by
      intro z hz
      obtain ⟨-, hz0⟩ := Finset.mem_filter.mp hz
      rw [Finset.mem_singleton]; exact sqN_eq_zero (by omega)
    have := Finset.card_le_card hsub
    simp at this; omega
  -- second pigeonhole: a distance
  have hmaps2 : ∀ pq ∈ A.offDiag, sqN (pq.2 - pq.1) ∈ Finset.Icc 1 (d * m ^ 2) := by
    intro pq hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq
    have hpB := (Finset.mem_filter.mp hp).1
    have hqB := (Finset.mem_filter.mp hq).1
    apply Finset.mem_Icc.mpr
    constructor
    · by_contra h0
      apply hne
      have := sqN_eq_zero (d := d) (z := pq.2 - pq.1) (by omega)
      exact (sub_eq_zero.mp this).symm
    · exact sqN_le (fun i => by
        have h1 := hBmem _ hpB i; have h2 := hBmem _ hqB i
        simp only [Pi.sub_apply]; omega)
  have hdm : 0 < d * m ^ 2 := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0; simp at h2
    · positivity
  obtain ⟨t0, ht0, hP⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps2
    ⟨1, Finset.mem_Icc.mpr ⟨le_refl _, hdm⟩⟩ (by
      rw [Nat.card_Icc, Finset.offDiag_card, Nat.add_sub_cancel]
      rw [← ha, show a * a - a = a * (a - 1) by rw [Nat.mul_sub_one]]
      exact Nat.mul_div_le _ _)
  have ht1 : 1 ≤ t0 := (Finset.mem_Icc.mp ht0).1
  set Pairs := A.offDiag.filter (fun pq => sqN (pq.2 - pq.1) = t0) with hPairs
  set Sint := A ∪ Pairs.image (fun pq => 2 • pq.1 - pq.2) with hSint
  set SE := Sint.image emb with hSE
  -- norms
  have hnormA : ∀ z ∈ A, ‖emb z‖ = √(s : ℝ) := by
    intro z hz; rw [norm_emb, (Finset.mem_filter.mp hz).2]
  have hdist : ∀ pq ∈ Pairs, ‖emb pq.2 - emb pq.1‖ = √(t0 : ℝ) := by
    intro pq hpq; rw [emb_sub, norm_emb, (Finset.mem_filter.mp hpq).2]
  have hrs : (√(s : ℝ)) ^ 2 = s := Real.sq_sqrt (by positivity)
  have hrt : (√(t0 : ℝ)) ^ 2 = t0 := Real.sq_sqrt (by positivity)
  have hnormO : ∀ pq ∈ Pairs, ‖emb (2 • pq.1 - pq.2)‖ =
      √((√(s : ℝ)) ^ 2 + 2 * (√(t0 : ℝ)) ^ 2) := by
    intro pq hpq
    obtain ⟨hp, hq, -⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hpq).1
    have := outer_norm_sq (emb pq.1) (emb pq.2) (√(s : ℝ)) (√(t0 : ℝ))
      (hnormA _ hp) (hnormA _ hq) (hdist pq hpq)
    rw [emb_outer] at this
    rw [← this, Real.sqrt_sq (norm_nonneg _)]
  have hne_r : √(s : ℝ) ≠ √((√(s : ℝ)) ^ 2 + 2 * (√(t0 : ℝ)) ^ 2) := by
    rw [hrs, hrt]
    intro h
    have h' := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h'
    have : (1 : ℝ) ≤ t0 := by exact_mod_cast ht1
    linarith
  have hSEnorm : ∀ x ∈ SE, ‖x‖ = √(s : ℝ) ∨ ‖x‖ = √((√(s : ℝ)) ^ 2 + 2 * (√(t0 : ℝ)) ^ 2) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp hz with hz | hz
    · exact Or.inl (hnormA z hz)
    · obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hz
      exact Or.inr (hnormO pq hpq)
  have hinner : ∀ z ∈ Sint, ‖emb z‖ = √(s : ℝ) → z ∈ A := by
    intro z hz hn
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hz
    · obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hz
      exact absurd (hn.symm.trans (hnormO pq hpq)) hne_r
  have hclosed : ∀ p ∈ SE, ∀ q ∈ SE, ‖p‖ = √(s : ℝ) → ‖q‖ = √(s : ℝ) →
      ‖q - p‖ = √(t0 : ℝ) → (2 : ℝ) • p - q ∈ SE := by
    intro p hp q hq hpn hqn hpq
    obtain ⟨zp, hzp, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨zq, hzq, rfl⟩ := Finset.mem_image.mp hq
    have hpA := hinner zp hzp hpn
    have hqA := hinner zq hzq hqn
    have hsq : sqN (zq - zp) = t0 := by
      rw [emb_sub, norm_emb] at hpq
      have h' := congrArg (· ^ 2) hpq
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h'
      exact_mod_cast h'
    have hne : zp ≠ zq := by
      intro h; rw [h, sub_self] at hsq; simp [sqN] at hsq; omega
    have hmem : (zp, zq) ∈ Pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hpA, hqA, hne⟩, hsq⟩
    rw [emb_outer]
    exact Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem))
  have hspos : 0 < √(s : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hs1)
  have htpos : 0 < √(t0 : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast ht1)
  obtain ⟨S₂, hcard, h5, hlines⟩ :=
    sphere_construction_planar SE (√(s : ℝ)) (√(t0 : ℝ)) hspos htpos hSEnorm hclosed
  have hSEcard : SE.card = Sint.card := Finset.card_image_of_injective _ emb_injective
  refine ⟨S₂, a, Pairs.card, h5, ?_, ?_, hs, hP, ?_⟩
  · rw [hcard, hSEcard]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [← hBcard]; exact Finset.card_le_card (Finset.filter_subset _ _)
    · have hsub : Pairs.image (fun pq => 2 • pq.1 - pq.2) ⊆
          Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (2 * m)) := by
        intro z hz
        obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hp, hq, -⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hpq).1
        apply Fintype.mem_piFinset.mpr
        intro i
        have h1 := hBmem _ (Finset.mem_filter.mp hp).1 i
        have h2 := hBmem _ (Finset.mem_filter.mp hq).1 i
        simp only [Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply,
          Finset.mem_Icc]
        omega
      refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
      rw [Fintype.card_piFinset]; simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 1; omega
  · rw [hcard, hSEcard]
    exact Finset.card_le_card Finset.subset_union_left
  · refine le_trans ?_ hlines
    apply Finset.card_le_card_of_injOn (fun pq => (emb pq.1, emb pq.2))
    · intro pq hpq
      obtain ⟨hp, hq, -⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hpq).1
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product]
      refine ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_union_left _ hp),
        Finset.mem_image_of_mem _ (Finset.mem_union_left _ hq)⟩, hnormA _ hp, hnormA _ hq,
        hdist pq hpq⟩
    · intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (emb_injective h.1) (emb_injective h.2)

/- ### (e2) The asymptotic statement -/

/-- The real-number chain from the two pigeonhole bounds to `n² ≤ C t`. -/
theorem real_core (M Dr Dp K a P t n : ℝ) (hDp : 0 < Dp) (hDpDr : Dp ≤ Dr)
    (hMD : 4 * Dr ≤ M) (hbig : 16 * Dr ^ 3 ≤ M ^ 2)
    (F1 : M < (a + 1) * Dr) (F2 : a * (a - 1) < (P + 1) * Dp) (hP : P ≤ 2 * t)
    (han : a ≤ n) (hK : 0 ≤ K) (F4 : n ≤ K * M) :
    n ^ 2 ≤ 32 * Dr ^ 2 * Dp * K ^ 2 * t ∧ M ≤ 2 * Dr * n := by
  have hDr : 0 < Dr := lt_of_lt_of_le hDp hDpDr
  have hM : 0 < M := by linarith
  -- a > 3
  have ha3 : 3 < a := by
    by_contra h; push Not at h
    have : (a + 1) * Dr ≤ 4 * Dr := by nlinarith
    linarith
  -- 2 a Dr > M
  have s1 : M < 2 * a * Dr := by nlinarith
  -- M² < 4 a² Dr²
  have s4 : M ^ 2 < 4 * a ^ 2 * Dr ^ 2 := by nlinarith
  -- a² ≤ 2 a (a-1)
  have s3 : a ^ 2 ≤ 2 * (a * (a - 1)) := by nlinarith
  -- M² < 8 (P+1) Dp Dr²
  have s5 : M ^ 2 < 8 * (P + 1) * Dp * Dr ^ 2 := by
    have h1 : 4 * a ^ 2 * Dr ^ 2 ≤ 8 * (a * (a - 1)) * Dr ^ 2 := by nlinarith [sq_nonneg Dr]
    have h2 : 8 * (a * (a - 1)) * Dr ^ 2 < 8 * ((P + 1) * Dp) * Dr ^ 2 := by
      have : 0 < Dr ^ 2 := by positivity
      nlinarith
    nlinarith
  -- P ≥ 1
  have hP1 : 1 ≤ P := by
    by_contra h; push Not at h
    have h1 : 8 * (P + 1) * Dp * Dr ^ 2 < 16 * Dp * Dr ^ 2 := by
      have : 0 < Dp * Dr ^ 2 := by positivity
      nlinarith
    have h2 : 16 * Dp * Dr ^ 2 ≤ 16 * Dr ^ 3 := by
      have : 0 < Dr ^ 2 := by positivity
      nlinarith
    linarith
  -- M² ≤ 32 Dr² Dp t
  have s7 : M ^ 2 ≤ 32 * Dr ^ 2 * Dp * t := by
    have h1 : 8 * (P + 1) * Dp * Dr ^ 2 ≤ 16 * P * Dp * Dr ^ 2 := by
      have : 0 < Dp * Dr ^ 2 := by positivity
      nlinarith
    have h2 : 16 * P * Dp * Dr ^ 2 ≤ 32 * t * Dp * Dr ^ 2 := by
      have : 0 < Dp * Dr ^ 2 := by positivity
      nlinarith
    nlinarith
  have hn0 : 0 ≤ n := by linarith
  refine ⟨?_, by nlinarith⟩
  have h8 : n ^ 2 ≤ K ^ 2 * M ^ 2 := by
    have := pow_le_pow_left₀ hn0 F4 2
    rwa [mul_pow] at this
  calc n ^ 2 ≤ K ^ 2 * M ^ 2 := h8
    _ ≤ K ^ 2 * (32 * Dr ^ 2 * Dp * t) := by gcongr
    _ = 32 * Dr ^ 2 * Dp * K ^ 2 * t := by ring

/-- From `n² ≤ C t` and `C^k ≤ n` to `n^(2k-1) ≤ t^k`. -/
theorem final_power (n t C : ℝ) (k : ℕ) (hk : 1 ≤ k) (hC : 0 < C) (hn : 0 < n) (ht : 0 ≤ t)
    (h1 : n ^ 2 ≤ C * t) (h2 : C ^ k ≤ n) : n ^ (2 * k - 1) ≤ t ^ k := by
  have key : n ^ (2 * k) ≤ C ^ k * t ^ k := by
    rw [pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 k
  have e : n ^ (2 * k) = n ^ (2 * k - 1) * n := by rw [← pow_succ]; congr 1; omega
  have h3 : C ^ k * t ^ k ≤ n * t ^ k := mul_le_mul_of_nonneg_right h2 (by positivity)
  have h4 : n ^ (2 * k - 1) * n ≤ t ^ k * n := by rw [← e]; linarith
  exact le_of_mul_le_mul_right h4 hn

theorem two_pow_ge_one (j : ℕ) : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)

open scoped Classical in
/-- **Kernel-checked Solymosi–Stojaković lower bound.** For every `k ≥ 1` there are arbitrarily
large planar sets with no five collinear points and `|S|^(2k-1) ≤ t₄(S)^k`, i.e. at least
`|S|^(2 - 1/k)` four-point lines. So the `o(n²)` of Erdős 101 cannot be improved to
`O(n^(2-ε))` for any `ε > 0`. -/
theorem many_four_point_lines (k : ℕ) (hk : 1 ≤ k) (N : ℕ) :
    ∃ S : Finset ℝ², N ≤ S.card ∧ NonCollinearFor 5 (S : Set ℝ²) ∧
      S.card ^ (2 * k - 1) ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard ^ k := by
  obtain ⟨d, hd⟩ : ∃ d, d = 13 * k + 12 + N := ⟨_, rfl⟩
  have hgap : k * (13 * d + 10) + 3 * d + 3 ≤ d ^ 2 := by
    have : (13 * k + 12) * d ≤ d * d := Nat.mul_le_mul_right d (by omega)
    nlinarith
  have hd1 : 1 ≤ d := by omega
  -- natural-number facts about m = 2^d
  have hm2 : (2 ^ d) ^ 2 = 2 ^ (2 * d) := by rw [← pow_mul, mul_comm]
  have hmd : (2 ^ d) ^ d = 2 ^ (d ^ 2) := by rw [← pow_mul, sq]
  have hdle : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  have hDle : d * (2 ^ d) ^ 2 + 1 ≤ 2 ^ (3 * d + 1) := by
    rw [hm2]
    have h1 : d * 2 ^ (2 * d) ≤ 2 ^ d * 2 ^ (2 * d) := Nat.mul_le_mul_right _ hdle
    have h3 : 2 ^ d * 2 ^ (2 * d) = 2 ^ (3 * d) := by rw [← pow_add]; ring_nf
    have h4 : 1 ≤ 2 ^ (3 * d) := Nat.one_le_two_pow
    rw [h3] at h1
    rw [pow_succ]; omega
  have hpre : 2 * (d * (2 ^ d) ^ 2 + 1) ≤ (2 ^ d) ^ d := by
    rw [hmd]
    calc 2 * (d * (2 ^ d) ^ 2 + 1) ≤ 2 * 2 ^ (3 * d + 1) := Nat.mul_le_mul_left 2 hDle
      _ = 2 ^ (3 * d + 2) := by rw [pow_succ, pow_succ, pow_succ]; ring
      _ ≤ 2 ^ (d ^ 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨S, a, P, h5, hn, han, ha, hP, hPt⟩ :=
    count_construction d (2 ^ d) Nat.one_le_two_pow hpre
  -- natural-number consequences of the floors
  have hdm : 0 < d * (2 ^ d) ^ 2 := by positivity
  have F1n : (2 ^ d) ^ d < (a + 1) * (d * (2 ^ d) ^ 2 + 1) := by
    have h := Nat.lt_mul_div_succ ((2 ^ d) ^ d) (show 0 < d * (2 ^ d) ^ 2 + 1 by positivity)
    calc (2 ^ d) ^ d < (d * (2 ^ d) ^ 2 + 1) * ((2 ^ d) ^ d / (d * (2 ^ d) ^ 2 + 1) + 1) := h
      _ ≤ (d * (2 ^ d) ^ 2 + 1) * (a + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (a + 1) * (d * (2 ^ d) ^ 2 + 1) := by ring
  have F2n : a * (a - 1) < (P + 1) * (d * (2 ^ d) ^ 2) := by
    have h := Nat.lt_mul_div_succ (a * (a - 1)) hdm
    calc a * (a - 1) < (d * (2 ^ d) ^ 2) * (a * (a - 1) / (d * (2 ^ d) ^ 2) + 1) := h
      _ ≤ (d * (2 ^ d) ^ 2) * (P + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (P + 1) * (d * (2 ^ d) ^ 2) := by ring
  have F4n : S.card ≤ (1 + 4 ^ d) * (2 ^ d) ^ d := by
    have h1 : (3 * 2 ^ d + 1) ^ d ≤ 4 ^ d * (2 ^ d) ^ d := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by have := Nat.one_le_two_pow (n := d); omega) d
    calc S.card ≤ (2 ^ d) ^ d + (3 * 2 ^ d + 1) ^ d := hn
      _ ≤ (2 ^ d) ^ d + 4 ^ d * (2 ^ d) ^ d := Nat.add_le_add_left h1 _
      _ = (1 + 4 ^ d) * (2 ^ d) ^ d := by ring
  have ha1 : 1 ≤ a := by
    by_contra h0; push Not at h0
    have : a = 0 := by omega
    subst this; simp at F1n
    have := hpre; omega
  -- move to ℝ
  set M : ℝ := (2 : ℝ) ^ (d ^ 2) with hM
  set Dr : ℝ := ((d * (2 ^ d) ^ 2 + 1 : ℕ) : ℝ) with hDr
  set Dp : ℝ := ((d * (2 ^ d) ^ 2 : ℕ) : ℝ) with hDp
  set K : ℝ := 1 + 4 ^ d with hK
  have hMc : (((2 ^ d) ^ d : ℕ) : ℝ) = M := by rw [hM, hmd]; push_cast; ring
  have hDpos : 0 < Dp := by rw [hDp]; exact_mod_cast hdm
  have hDpDr : Dp ≤ Dr := by rw [hDp, hDr]; exact_mod_cast Nat.le_succ _
  have hDrle : Dr ≤ 2 ^ (3 * d + 1) := by rw [hDr]; exact_mod_cast hDle
  have hMbig : (2 : ℝ) ^ (3 * d + 3) * 2 ^ (k * (13 * d + 10)) ≤ M := by
    rw [hM, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hMD : 4 * Dr ≤ M := by
    have : 4 * Dr ≤ 2 ^ (3 * d + 3) := by
      rw [show 3 * d + 3 = (3 * d + 1) + 2 by ring, pow_add]; norm_num; linarith
    nlinarith [two_pow_ge_one (k * (13 * d + 10))]
  have hbig : 16 * Dr ^ 3 ≤ M ^ 2 := by
    have h1 : 16 * Dr ^ 3 ≤ 16 * ((2 : ℝ) ^ (3 * d + 1)) ^ 3 := by
      have : 0 ≤ Dr := by positivity
      gcongr
    have h2 : 16 * ((2 : ℝ) ^ (3 * d + 1)) ^ 3 = 2 ^ (9 * d + 7) := by
      rw [← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]; ring_nf
    have h3 : (2 : ℝ) ^ (9 * d + 7) ≤ M ^ 2 := by
      rw [hM, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    linarith
  have F1 : M < (a + 1) * Dr := by
    rw [← hMc, hDr]; exact_mod_cast F1n
  have F2 : (a : ℝ) * (a - 1) < (P + 1) * Dp := by
    have hc : ((a * (a - 1) : ℕ) : ℝ) = (a : ℝ) * (a - 1) := by
      push_cast [Nat.cast_sub ha1]; ring
    rw [← hc, hDp]; exact_mod_cast F2n
  have hP2 : (P : ℝ) ≤ 2 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by exact_mod_cast hPt
  have han' : (a : ℝ) ≤ S.card := by exact_mod_cast han
  have F4 : (S.card : ℝ) ≤ K * M := by
    rw [← hMc, hK]; exact_mod_cast F4n
  obtain ⟨hmain, hlow⟩ := real_core M Dr Dp K a P _ _ hDpos hDpDr hMD hbig F1 F2 hP2 han'
    (by positivity) F4
  set C : ℝ := 32 * Dr ^ 2 * Dp * K ^ 2 with hC
  have hCpos : 0 < C := by positivity
  have hCle : C ≤ (2 : ℝ) ^ (13 * d + 10) := by
    have e1 : K ≤ 2 ^ (2 * d + 1) := by
      have : (4 : ℝ) ^ d = 2 ^ (2 * d) := by rw [pow_mul]; norm_num
      rw [hK, this, pow_succ]; linarith [two_pow_ge_one (2 * d)]
    have e2 : Dp ≤ 2 ^ (3 * d + 1) := hDpDr.trans hDrle
    calc C = 32 * Dr ^ 2 * Dp * K ^ 2 := rfl
      _ ≤ 32 * ((2 : ℝ) ^ (3 * d + 1)) ^ 2 * 2 ^ (3 * d + 1) * ((2 : ℝ) ^ (2 * d + 1)) ^ 2 := by
          gcongr
      _ = (2 : ℝ) ^ (13 * d + 10) := by
          rw [← pow_mul, ← pow_mul, show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_add, ← pow_add,
            ← pow_add]; congr 1; ring
  have hpowk : C ^ k ≤ (2 : ℝ) ^ (k * (13 * d + 10)) := by
    rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ hCpos.le hCle k
  have hnlow : (2 : ℝ) ^ (k * (13 * d + 10)) ≤ S.card := by
    have h2Dr : 2 * Dr ≤ 2 ^ (3 * d + 2) := by
      rw [show 3 * d + 2 = (3 * d + 1) + 1 by ring, pow_succ]; linarith
    have hM2 : (2 : ℝ) ^ (3 * d + 2) * 2 ^ (k * (13 * d + 10)) ≤ M := by
      refine le_trans ?_ hMbig
      gcongr
      · norm_num
      · omega
    have : (2 : ℝ) ^ (3 * d + 2) * 2 ^ (k * (13 * d + 10)) ≤ 2 ^ (3 * d + 2) * S.card := by
      have h3 : 2 * Dr * (S.card : ℝ) ≤ 2 ^ (3 * d + 2) * S.card :=
        mul_le_mul_of_nonneg_right h2Dr (by positivity)
      linarith
    exact le_of_mul_le_mul_left this (by positivity)
  refine ⟨S, ?_, h5, ?_⟩
  · have hN : (N : ℝ) ≤ 2 ^ (k * (13 * d + 10)) := by
      have h := (Nat.lt_two_pow_self (n := k * (13 * d + 10))).le
      have : N ≤ k * (13 * d + 10) := by nlinarith
      exact_mod_cast this.trans h
    exact_mod_cast (show (N : ℝ) ≤ S.card by linarith)
  · have hnpos : (0 : ℝ) < S.card := lt_of_lt_of_le (by positivity) hnlow
    have := final_power (S.card : ℝ) ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) C k hk hCpos
      hnpos (by positivity) hmain (hpowk.trans hnlow)
    exact_mod_cast this

end OMA.Erdos101Spheres



/-!
# Focal-triangle three-web extraction on a linear minimum-degree core

For each point `p ∈ V`, the disjoint triples of neighbors on its `≥ τ |V|` four-point
lines produce at least `3 τ |V|` neighbors `q ∈ N(p)`. Because `NonCollinearFor 5 V`
caps every line at most 4 points of `V`, sequentially choosing `q1 ∈ N(p)`,
`q2 ∈ N(p) \ line[q1, p]`, and `q3 ∈ N(p) \ (line[q1, p] ∪ line[q2, p] ∪ line[q1, q2])`
yields at least `(2 τ |V|)^3 = 8 τ^3 |V|^3` non-collinear focal triangles `(q1, q2, q3)`
with `p` strictly off all three side lines. Summing over all `p ∈ V` and averaging over
`V × V × V` extracts a focal triangle `(q1, q2, q3)` whose fiber `W ⊆ V` has cardinality
at least `8 τ^3 |V|`.
-/

open EuclideanGeometry
open scoped Classical

namespace Erdos101R5H1Proof

lemma line_cap_four {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²))
    {a b : ℝ²} : (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨W, hWsub, hW5⟩ := Finset.exists_subset_card_eq
    (by omega : 5 ≤ (V.filter (fun p => p ∈ line[ℝ, a, b])).card)
  have hWV : (W : Set ℝ²) ⊆ (V : Set ℝ²) :=
    Finset.coe_subset.mpr (hWsub.trans (Finset.filter_subset _ V))
  have hW_sub_L : (W : Set ℝ²) ⊆ (line[ℝ, a, b] : Set ℝ²) := fun x hx =>
    (Finset.mem_filter.mp (hWsub hx)).2
  have hLcol : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
    refine ⟨b -ᵥ a, fun x hx => ?_⟩
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
  exact hnc (W : Set ℝ²) hWV W.finite_toSet (by rw [Set.ncard_coe_finset]; exact hW5) (hLcol.subset hW_sub_L)

lemma not_mem_line_swap {a b c : ℝ²} (hab : a ≠ b) (hcb : c ∉ line[ℝ, a, b]) :
    b ∉ line[ℝ, a, c] := by
  intro hmem
  have heq : line[ℝ, a, b] = line[ℝ, a, c] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a c) hmem hab
  exact hcb (heq ▸ right_mem_affineSpan_pair ℝ a c)

lemma not_collinear_of_not_mem_line {a b c : ℝ²} (hab : a ≠ b) (hc : c ∉ line[ℝ, a, b]) :
    ¬ Collinear ℝ ({a, b, c} : Set ℝ²) := by
  intro hcol
  rw [collinear_iff_of_mem (Set.mem_insert a _)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨rb, hrb⟩ := hv b (Set.mem_insert_of_mem a (Set.mem_insert b _))
  obtain ⟨rc, hrc⟩ := hv c (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c)))
  have hrb0 : rb ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_vadd] at hrb
    exact hab hrb.symm
  have hmem : c ∈ line[ℝ, a, b] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨rc / rb, ?_⟩
    rw [AffineMap.lineMap_apply, hrb, hrc, vadd_vsub, smul_smul, div_mul_cancel₀ _ hrb0]
  exact hc hmem

lemma neighbors_card_ge {V : Finset ℝ²} {p : ℝ²} (hp : p ∈ V)
    {A : Finset (AffineSubspace ℝ ℝ²)} (hA : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    3 * A.card ≤ (V.filter (fun q => q ≠ p ∧ line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²))).card := by
  let Np := V.filter (fun q => q ≠ p ∧ line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²))
  let others (L : AffineSubspace ℝ ℝ²) : Finset ℝ² := (V.filter (fun q => q ∈ L)).erase p
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    obtain ⟨hqp, hq1'⟩ := Finset.mem_erase.mp hq1
    have hq2' := (Finset.mem_erase.mp hq2).2
    have h1 : line[ℝ, q, p] = L1 :=
      OMA.R_Erdos101_erdos_101_R5.line_through (hA L1 hL1).2 (Finset.mem_filter.mp hq1').2 (hA L1 hL1).1 hqp
    have h2 : line[ℝ, q, p] = L2 :=
      OMA.R_Erdos101_erdos_101_R5.line_through (hA L2 hL2).2 (Finset.mem_filter.mp hq2').2 (hA L2 hL2).1 hqp
    exact hne (h1.symm.trans h2)
  have hcard : ∀ L ∈ A, (others L).card = 3 := by
    intro L hL
    have h4 := OMA.R_Erdos101_erdos_101_R5.four_points (hA L hL).2
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, (hA L hL).1⟩), h4]
  have hsub : A.biUnion others ⊆ Np := by
    intro q hq
    obtain ⟨L, hLA, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqVL⟩ := Finset.mem_erase.mp hqL
    obtain ⟨hqV, hqmem⟩ := Finset.mem_filter.mp hqVL
    have hline : line[ℝ, q, p] = L :=
      OMA.R_Erdos101_erdos_101_R5.line_through (hA L hLA).2 hqmem (hA L hLA).1 hqp
    exact Finset.mem_filter.mpr ⟨hqV, hqp, hline.symm ▸ (hA L hLA).2⟩
  calc 3 * A.card = ∑ _L ∈ A, 3 := by simp [mul_comm]
    _ = ∑ L ∈ A, (others L).card := Finset.sum_congr rfl fun L hL => (hcard L hL).symm
    _ = (A.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Np.card := Finset.card_le_card hsub

end Erdos101R5H1Proof

namespace Erdos101R5H1Proof

/-- Explicit form of the R5.H1 extraction (proof of PR #46037): if every point of a five-free
`V` lies on `≥ τ |V|` four-point lines and `τ |V| ≥ 12`, some focal triangle has a fiber of size
`≥ 8 τ³ |V|`. -/
theorem focal_extract (τ : ℝ) (hτ : 0 < τ) (V : Finset ℝ²) (h12 : (12 : ℝ) ≤ τ * (V.card : ℝ))
    (hnc : NonCollinearFor 5 (V : Set ℝ²))
    (hstars : ∀ p ∈ V, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * (V.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    ∃ q1 q2 q3 : ℝ², q1 ∈ V ∧ q2 ∈ V ∧ q3 ∈ V ∧
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) ∧
        ∃ W : Finset ℝ², W ⊆ V ∧ 8 * τ ^ 3 * (V.card : ℝ) ≤ W.card ∧
          ∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
            line[ℝ, q1, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
            line[ℝ, q2, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
            line[ℝ, q3, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
  let η : ℝ := 8 * τ ^ 3
  have hVR_pos : (0 : ℝ) < (V.card : ℝ) := by
    by_contra h0
    have : (V.card : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
    rw [this, mul_zero] at h12
    norm_num at h12
  have hVpos : 0 < V.card := by exact_mod_cast hVR_pos
  let valid : ℝ² → ℝ² × ℝ² × ℝ² → Prop := fun p q =>
    ¬ Collinear ℝ ({q.1, q.2.1, q.2.2} : Set ℝ²) ∧
    p ∉ line[ℝ, q.1, q.2.1] ∧ p ∉ line[ℝ, q.2.1, q.2.2] ∧ p ∉ line[ℝ, q.2.2, q.1] ∧
    line[ℝ, q.1, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
    line[ℝ, q.2.1, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
    line[ℝ, q.2.2, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)
  let Q3 : Finset (ℝ² × ℝ² × ℝ²) := V ×ˢ (V ×ˢ V)
  have hgood_p : ∀ p ∈ V,
      8 * τ ^ 3 * (V.card : ℝ) ^ 3 ≤ ((Q3.filter (fun q => valid p q)).card : ℝ) := by
    intro p hpV
    obtain ⟨Ap, hAp_card, hAp⟩ := hstars p hpV
    let Np := V.filter (fun q => q ≠ p ∧ line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²))
    have hNp_card : 3 * τ * (V.card : ℝ) ≤ (Np.card : ℝ) := by
      have h3 := Erdos101R5H1Proof.neighbors_card_ge hpV hAp
      have h3R : (3 : ℝ) * (Ap.card : ℝ) ≤ (Np.card : ℝ) := by exact_mod_cast h3
      linarith
    have h2tau : 2 * τ * (V.card : ℝ) ≤ (Np.card : ℝ) - 12 := by linarith
    let N2 (q1 : ℝ²) : Finset ℝ² := Np \ (V.filter (fun x => x ∈ line[ℝ, q1, p]))
    let N3 (q1 q2 : ℝ²) : Finset ℝ² :=
      Np \ ((V.filter (fun x => x ∈ line[ℝ, q1, p])) ∪
            (V.filter (fun x => x ∈ line[ℝ, q2, p])) ∪
            (V.filter (fun x => x ∈ line[ℝ, q1, q2])))
    have hN2_card : ∀ q1, 2 * τ * (V.card : ℝ) ≤ ((N2 q1).card : ℝ) := by
      intro q1
      have hcap := Erdos101R5H1Proof.line_cap_four hnc (a := q1) (b := p)
      have hsdiff : Np.card - (V.filter (fun x => x ∈ line[ℝ, q1, p])).card ≤ (N2 q1).card :=
        Finset.le_card_sdiff _ _
      have hsdiffR : (Np.card : ℝ) - 4 ≤ ((N2 q1).card : ℝ) := by
        have h1 : (Np.card : ℝ) ≤ ((N2 q1).card : ℝ) + ((V.filter (fun x => x ∈ line[ℝ, q1, p])).card : ℝ) := by
          exact_mod_cast (show Np.card ≤ (N2 q1).card + (V.filter (fun x => x ∈ line[ℝ, q1, p])).card by omega)
        have hcapR : ((V.filter (fun x => x ∈ line[ℝ, q1, p])).card : ℝ) ≤ 4 := by exact_mod_cast hcap
        linarith
      linarith
    have hN3_card : ∀ q1 q2, 2 * τ * (V.card : ℝ) ≤ ((N3 q1 q2).card : ℝ) := by
      intro q1 q2
      have hcap1 := Erdos101R5H1Proof.line_cap_four hnc (a := q1) (b := p)
      have hcap2 := Erdos101R5H1Proof.line_cap_four hnc (a := q2) (b := p)
      have hcap3 := Erdos101R5H1Proof.line_cap_four hnc (a := q1) (b := q2)
      let bad := (V.filter (fun x => x ∈ line[ℝ, q1, p])) ∪
                 (V.filter (fun x => x ∈ line[ℝ, q2, p])) ∪
                 (V.filter (fun x => x ∈ line[ℝ, q1, q2]))
      have hbad_le : bad.card ≤ 12 := by
        have h1 := Finset.card_union_le
          ((V.filter (fun x => x ∈ line[ℝ, q1, p])) ∪ (V.filter (fun x => x ∈ line[ℝ, q2, p])))
          (V.filter (fun x => x ∈ line[ℝ, q1, q2]))
        have h2 := Finset.card_union_le
          (V.filter (fun x => x ∈ line[ℝ, q1, p])) (V.filter (fun x => x ∈ line[ℝ, q2, p]))
        dsimp only [bad]
        omega
      have hsdiff : Np.card - bad.card ≤ (N3 q1 q2).card := Finset.le_card_sdiff _ _
      have hsdiffR : (Np.card : ℝ) - 12 ≤ ((N3 q1 q2).card : ℝ) := by
        have h1 : (Np.card : ℝ) ≤ ((N3 q1 q2).card : ℝ) + (bad.card : ℝ) := by
          exact_mod_cast (show Np.card ≤ (N3 q1 q2).card + bad.card by omega)
        have hbadR : (bad.card : ℝ) ≤ 12 := by exact_mod_cast hbad_le
        linarith
      linarith
    let G := Np.biUnion (fun q1 => (N2 q1).biUnion (fun q2 => (N3 q1 q2).image (fun q3 => (q1, q2, q3))))
    have hG_sub : G ⊆ Q3.filter (fun q => valid p q) := by
      intro q hq
      obtain ⟨q1, hq1, hq'⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨q2, hq2, hq''⟩ := Finset.mem_biUnion.mp hq'
      obtain ⟨q3, hq3, rfl⟩ := Finset.mem_image.mp hq''
      obtain ⟨hq1V, hq1p, hL1⟩ := Finset.mem_filter.mp hq1
      obtain ⟨hq2Np, hq2not⟩ := Finset.mem_sdiff.mp hq2
      obtain ⟨hq2V, hq2p, hL2⟩ := Finset.mem_filter.mp hq2Np
      obtain ⟨hq3Np, hq3not⟩ := Finset.mem_sdiff.mp hq3
      obtain ⟨hq3V, hq3p, hL3⟩ := Finset.mem_filter.mp hq3Np
      have hq2_not_L1 : q2 ∉ line[ℝ, q1, p] := fun hm =>
        hq2not (Finset.mem_filter.mpr ⟨hq2V, hm⟩)
      have hq3_not_L1 : q3 ∉ line[ℝ, q1, p] := fun hm =>
        hq3not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq3V, hm⟩)))
      have hq3_not_L2 : q3 ∉ line[ℝ, q2, p] := fun hm =>
        hq3not (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq3V, hm⟩)))
      have hq3_not_12 : q3 ∉ line[ℝ, q1, q2] := fun hm =>
        hq3not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq3V, hm⟩))
      have hq12 : q1 ≠ q2 := fun he => hq2_not_L1 (he ▸ left_mem_affineSpan_pair ℝ q1 p)
      have hp_not_12 : p ∉ line[ℝ, q1, q2] :=
        Erdos101R5H1Proof.not_mem_line_swap hq1p hq2_not_L1
      have hp_not_23 : p ∉ line[ℝ, q2, q3] :=
        Erdos101R5H1Proof.not_mem_line_swap hq2p hq3_not_L2
      have hp_not_31 : p ∉ line[ℝ, q3, q1] := by
        have h13 : p ∉ line[ℝ, q1, q3] := Erdos101R5H1Proof.not_mem_line_swap hq1p hq3_not_L1
        rwa [Set.pair_comm q3 q1]
      have hncol : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) :=
        Erdos101R5H1Proof.not_collinear_of_not_mem_line hq12 hq3_not_12
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq1V, Finset.mem_product.mpr ⟨hq2V, hq3V⟩⟩,
        hncol, hp_not_12, hp_not_23, hp_not_31, hL1, hL2, hL3⟩
    have hG_card : G.card = ∑ q1 ∈ Np, ∑ q2 ∈ N2 q1, (N3 q1 q2).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun q1 _ => ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun q2 _ => ?_
          exact Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj (Prod.mk.inj h).2).2
        · intro a _ b _ hab
          refine Finset.disjoint_left.mpr fun x hxa hxb => ?_
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxa
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hxb
          exact hab (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
      · intro a _ b _ hab
        refine Finset.disjoint_left.mpr fun x hxa hxb => ?_
        obtain ⟨_, _, hx1⟩ := Finset.mem_biUnion.mp hxa
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, hx2⟩ := Finset.mem_biUnion.mp hxb
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
        exact hab (Prod.mk.inj heq).1.symm
    have hG_ge : 8 * τ ^ 3 * (V.card : ℝ) ^ 3 ≤ (G.card : ℝ) := by
      have hGR : (G.card : ℝ) = ∑ q1 ∈ Np, ∑ q2 ∈ N2 q1, ((N3 q1 q2).card : ℝ) := by
        rw [hG_card]; push_cast; rfl
      rw [hGR]
      have hinner : ∀ q1 ∈ Np, (2 * τ * (V.card : ℝ)) ^ 2 ≤
          ∑ q2 ∈ N2 q1, ((N3 q1 q2).card : ℝ) := by
        intro q1 _
        calc (2 * τ * (V.card : ℝ)) ^ 2
            = (2 * τ * (V.card : ℝ)) * (2 * τ * (V.card : ℝ)) := sq _
          _ ≤ ((N2 q1).card : ℝ) * (2 * τ * (V.card : ℝ)) :=
              mul_le_mul_of_nonneg_right (hN2_card q1) (by positivity)
          _ = ∑ _q2 ∈ N2 q1, (2 * τ * (V.card : ℝ)) := by simp
          _ ≤ ∑ q2 ∈ N2 q1, ((N3 q1 q2).card : ℝ) :=
              Finset.sum_le_sum fun q2 _ => hN3_card q1 q2
      calc 8 * τ ^ 3 * (V.card : ℝ) ^ 3
          = (2 * τ * (V.card : ℝ)) * (2 * τ * (V.card : ℝ)) ^ 2 := by ring
        _ ≤ (Np.card : ℝ) * (2 * τ * (V.card : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ∑ _q1 ∈ Np, (2 * τ * (V.card : ℝ)) ^ 2 := by simp
        _ ≤ ∑ q1 ∈ Np, ∑ q2 ∈ N2 q1, ((N3 q1 q2).card : ℝ) :=
            Finset.sum_le_sum hinner
    have hle : (G.card : ℝ) ≤ ((Q3.filter (fun q => valid p q)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hG_sub
    exact hG_ge.trans hle
  have hswap : (∑ p ∈ V, (Q3.filter (fun q => valid p q)).card) =
      ∑ q ∈ Q3, (V.filter (fun p => valid p q)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p q => valid p q)
  have hQ3_ne : Q3.Nonempty := by
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp hVpos
    exact ⟨(v0, v0, v0), Finset.mem_product.mpr ⟨hv0, Finset.mem_product.mpr ⟨hv0, hv0⟩⟩⟩
  obtain ⟨q, hqQ3, hq_max⟩ := Finset.exists_max_image Q3 (fun q => (V.filter (fun p => valid p q)).card) hQ3_ne
  let W := V.filter (fun p => valid p q)
  have hsum_lo : 8 * τ ^ 3 * (V.card : ℝ) ^ 4 ≤ ∑ q' ∈ Q3, ((V.filter (fun p => valid p q')).card : ℝ) := by
    have hswapR : (∑ p ∈ V, ((Q3.filter (fun q => valid p q)).card : ℝ)) =
        ∑ q' ∈ Q3, ((V.filter (fun p => valid p q')).card : ℝ) := by
      exact_mod_cast hswap
    rw [← hswapR]
    calc 8 * τ ^ 3 * (V.card : ℝ) ^ 4
        = (V.card : ℝ) * (8 * τ ^ 3 * (V.card : ℝ) ^ 3) := by ring
      _ = ∑ _p ∈ V, (8 * τ ^ 3 * (V.card : ℝ) ^ 3) := by simp
      _ ≤ ∑ p ∈ V, ((Q3.filter (fun q => valid p q)).card : ℝ) :=
          Finset.sum_le_sum hgood_p
  have hsum_hi : (∑ q' ∈ Q3, ((V.filter (fun p => valid p q')).card : ℝ)) ≤
      (V.card : ℝ) ^ 3 * (W.card : ℝ) := by
    have hQ3_card : (Q3.card : ℝ) = (V.card : ℝ) ^ 3 := by
      have h1 : Q3.card = V.card * (V.card * V.card) := by
        simp [Q3, Finset.card_product]
      have h1R : (Q3.card : ℝ) = (V.card : ℝ) * ((V.card : ℝ) * (V.card : ℝ)) := by exact_mod_cast h1
      linarith [show (V.card : ℝ) * ((V.card : ℝ) * (V.card : ℝ)) = (V.card : ℝ) ^ 3 by ring]
    calc (∑ q' ∈ Q3, ((V.filter (fun p => valid p q')).card : ℝ))
        ≤ ∑ _q' ∈ Q3, (W.card : ℝ) := Finset.sum_le_sum fun q' hq' => by exact_mod_cast hq_max q' hq'
      _ = (Q3.card : ℝ) * (W.card : ℝ) := by simp
      _ = (V.card : ℝ) ^ 3 * (W.card : ℝ) := by rw [hQ3_card]
  have hW_ge : η * (V.card : ℝ) ≤ (W.card : ℝ) := by
    have h1 : (V.card : ℝ) ^ 3 * (η * (V.card : ℝ)) ≤ (V.card : ℝ) ^ 3 * (W.card : ℝ) := by
      dsimp [η]
      linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hW_pos : 0 < W.card := by
    have hR : (0 : ℝ) < (W.card : ℝ) := lt_of_lt_of_le (by positivity) hW_ge
    exact_mod_cast hR
  obtain ⟨p0, hp0W⟩ := Finset.card_pos.mp hW_pos
  have hvalid0 : valid p0 q := (Finset.mem_filter.mp hp0W).2
  obtain ⟨hq1V, hq23⟩ := Finset.mem_product.mp hqQ3
  obtain ⟨hq2V, hq3V⟩ := Finset.mem_product.mp hq23
  refine ⟨q.1, q.2.1, q.2.2, hq1V, hq2V, hq3V, hvalid0.1, W, Finset.filter_subset _ V, hW_ge, ?_⟩
  intro p hpW
  exact (Finset.mem_filter.mp hpW).2.2


end Erdos101R5H1Proof



/-! Sharpness of the focal-triangle core `H2` of `Erdos101.erdos_101.R5`. -/

namespace OMA.Erdos101FocalSharp

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R5

/-- All hypotheses of `R5.H2` at parameter `η` (except the size threshold `N ≤ |V|`). -/
def FocalCore (η : ℝ) (V W : Finset ℝ²) (q1 q2 q3 : ℝ²) : Prop :=
  W ⊆ V ∧ NonCollinearFor 5 (V : Set ℝ²) ∧ q1 ∈ V ∧ q2 ∈ V ∧ q3 ∈ V ∧
  ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) ∧
  (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
    line[ℝ, q1, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
    line[ℝ, q2, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
    line[ℝ, q3, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) ∧
  Disjoint (W.image (fun p => line[ℝ, q1, p])) (W.image (fun p => line[ℝ, q2, p])) ∧
  Disjoint (W.image (fun p => line[ℝ, q2, p])) (W.image (fun p => line[ℝ, q3, p])) ∧
  Disjoint (W.image (fun p => line[ℝ, q3, p])) (W.image (fun p => line[ℝ, q1, p])) ∧
  η * (V.card : ℝ) ≤ (W.image (fun p => line[ℝ, q1, p])).card ∧
  η * (V.card : ℝ) ≤ (W.image (fun p => line[ℝ, q2, p])).card ∧
  η * (V.card : ℝ) ≤ (W.image (fun p => line[ℝ, q3, p])).card ∧
  (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ≤ A.card ∧
    ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²))

/-- `x ^ e ≥ M ^ e` with `x ≥ 0` gives `x ≥ M`. -/
lemma le_of_pow_le {x M : ℝ} {e : ℕ} (he : e ≠ 0) (hx : 0 ≤ x) (hM : 0 ≤ M)
    (h : M ^ e ≤ x ^ e) : M ≤ x :=
  (pow_le_pow_iff_left₀ hM hx he).mp h

/-- **The focal core is far from power-saving.** For every `k ≥ 2` and every `N` there is a
five-free `V` with `|V| ≥ N` and a focal configuration satisfying *all* hypotheses of `R5.H2`
at parameter `η` with `η ≥ |V| ^ (-6/(2k-1)) / 3`, while `|W| ≥ 3 η |V|`. -/
theorem focal_core_sharp (k : ℕ) (hk : 2 ≤ k) (N : ℕ) :
    ∃ (V W : Finset ℝ²) (q1 q2 q3 : ℝ²) (η : ℝ), N ≤ V.card ∧ 0 < η ∧
      FocalCore η V W q1 q2 q3 ∧
      1 ≤ (3 * η) ^ (2 * k - 1) * (V.card : ℝ) ^ 6 ∧
      3 * η * (V.card : ℝ) ≤ W.card := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hexp : 2 * (j + 2) - 1 = 2 * j + 3 := by omega
  set M : ℕ := max N 24 with hM
  obtain ⟨S, hSN, hS5, hSS⟩ := OMA.Erdos101Spheres.many_four_point_lines (j + 2) (by omega)
    (M ^ (2 * (j + 2)))
  rw [hexp] at hSS
  set n := S.card with hn
  set t := (linesWithPointsFor 4 (S : Set ℝ²)).ncard with ht
  have hM1 : 1 ≤ M := le_trans (by norm_num) (le_max_right N 24)
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ hM1) hSN
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  have ht1 : 1 ≤ t := by
    by_contra h0
    have : t = 0 := by omega
    rw [this, zero_pow (by omega)] at hSS
    have := Nat.one_le_pow (2 * j + 3) n hn1
    omega
  have htR : (0 : ℝ) < t := by exact_mod_cast ht1
  set δ : ℝ := (t : ℝ) / (n : ℝ) ^ 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hδn : δ * (n : ℝ) ^ 2 = t := by rw [hδ]; field_simp
  -- (iii) δ ≤ 1/12
  have hδle : δ ≤ 1 / 12 := by
    have hpb := pair_bound (S := S) (A := (four_lines_finite S).toFinset)
      (fun L hL => (Set.Finite.mem_toFinset _).mp hL)
    rw [← Set.ncard_eq_toFinset_card _ (four_lines_finite S)] at hpb
    have h12 : 12 * t ≤ n * n := hpb.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h12R : 12 * (t : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h12
    rw [hδ, div_le_iff₀ (by positivity)]
    linarith
  -- (i) δ^k n ≥ 1
  have hi : 1 ≤ δ ^ (j + 2) * n := by
    have h1 : (n : ℝ) ^ (2 * j + 3) ≤ (t : ℝ) ^ (j + 2) := by exact_mod_cast hSS
    rw [← hδn] at h1
    have h2 : (n : ℝ) ^ (2 * j + 3) * 1 ≤ (n : ℝ) ^ (2 * j + 3) * (δ ^ (j + 2) * n) := by
      calc (n : ℝ) ^ (2 * j + 3) * 1 ≤ (δ * (n : ℝ) ^ 2) ^ (j + 2) := by linarith
        _ = (n : ℝ) ^ (2 * j + 3) * (δ ^ (j + 2) * n) := by ring
    exact le_of_mul_le_mul_left h2 (by positivity)
  -- (ii) core
  obtain ⟨V, hVS, hVsize, hVdeg⟩ := min_degree_core hδpos hδn.le
  set m := V.card with hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hV5 : NonCollinearFor 5 (V : Set ℝ²) := hS5.subset (Finset.coe_subset.mpr hVS)
  -- (iv) (δ m)^(2k) ≥ n
  have hiv : (n : ℝ) ≤ (δ * m) ^ (2 * (j + 2)) := by
    have hsq : δ ^ 3 * (n : ℝ) ^ 2 ≤ (δ * m) ^ 2 := by
      have : δ ^ 2 * (6 * δ * (n : ℝ) ^ 2) ≤ δ ^ 2 * (m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hVsize (by positivity)
      nlinarith [pow_pos hδpos 3, sq_nonneg (n : ℝ)]
    have hpow : (δ ^ 3 * (n : ℝ) ^ 2) ^ (j + 2) ≤ ((δ * m) ^ 2) ^ (j + 2) :=
      pow_le_pow_left₀ (by positivity) hsq _
    have hid : (δ ^ 3 * (n : ℝ) ^ 2) ^ (j + 2) = (δ ^ (j + 2) * n) ^ 3 * (n : ℝ) ^ (2 * j + 1) := by
      ring
    have h3 : 1 ≤ (δ ^ (j + 2) * n) ^ 3 := one_le_pow₀ hi
    have h4 : (n : ℝ) ≤ (n : ℝ) ^ (2 * j + 1) := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ (2 * j + 1) := pow_le_pow_right₀ hnR (by omega)
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (2 * j + 1) := by positivity
    calc (n : ℝ) ≤ (n : ℝ) ^ (2 * j + 1) := h4
      _ ≤ (δ ^ (j + 2) * n) ^ 3 * (n : ℝ) ^ (2 * j + 1) := le_mul_of_one_le_left hnn h3
      _ = (δ ^ 3 * (n : ℝ) ^ 2) ^ (j + 2) := hid.symm
      _ ≤ ((δ * m) ^ 2) ^ (j + 2) := hpow
      _ = (δ * m) ^ (2 * (j + 2)) := by ring
  -- (v) δ m ≥ M
  have hv : (M : ℝ) ≤ δ * m := by
    apply le_of_pow_le (e := 2 * (j + 2)) (by omega) (by positivity) (Nat.cast_nonneg _)
    have : ((M ^ (2 * (j + 2)) : ℕ) : ℝ) ≤ n := by exact_mod_cast hSN
    push_cast at this
    linarith
  have hδm24 : (24 : ℝ) ≤ δ * m := le_trans (by exact_mod_cast le_max_right N 24) hv
  have hmN : N ≤ m := by
    have h1 : (N : ℝ) ≤ m := by
      have : (N : ℝ) ≤ M := by exact_mod_cast le_max_left N 24
      have : δ * m ≤ m := by nlinarith
      linarith
    exact_mod_cast h1
  -- (vi) focal extraction with τ = δ/2
  have h12 : (12 : ℝ) ≤ δ / 2 * m := by linarith
  obtain ⟨q1, q2, q3, hq1V, hq2V, hq3V, hnc, W, hWV, hWcard, hWweb⟩ :=
    Erdos101R5H1Proof.focal_extract (δ / 2) (by positivity) V h12 hV5 hVdeg
  have hWge : δ ^ 3 * (m : ℝ) ≤ W.card := by
    have : 8 * (δ / 2) ^ 3 * (m : ℝ) = δ ^ 3 * m := by ring
    linarith
  -- (vii) package
  set η : ℝ := δ ^ 3 / 3 with hη
  have hηpos : 0 < η := by positivity
  have hηδ : η ≤ δ / 2 := by
    have : δ ^ 3 ≤ δ := by
      have : δ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    rw [hη]; linarith
  obtain ⟨hne12, hne23, hne31⟩ := focal_vertices_pairwise_ne hnc
  have hqW : ∀ q, (q = q1 ∨ q = q2 ∨ q = q3) → q ∉ W := by
    rintro q hq hqW
    obtain ⟨a, b, c⟩ := focal_vertex_ne_of_not_mem_side (hWweb q hqW).1 (hWweb q hqW).2.1
      (hWweb q hqW).2.2.1
    rcases hq with rfl | rfl | rfl
    · exact a rfl
    · exact b rfl
    · exact c rfl
  have hpencil : ∀ q ∈ V, q ∉ W →
      (∀ p ∈ W, line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      η * (m : ℝ) ≤ (W.image (fun p => line[ℝ, q, p])).card := by
    intro q hqV hqW hfour
    have hnat : (W.card : ℝ) ≤ 3 * ((W.image (fun p => line[ℝ, q, p])).card : ℝ) := by
      exact_mod_cast focal_pencil_size_bound hWV hqV hqW hfour
    rw [hη]; nlinarith
  refine ⟨V, W, q1, q2, q3, η, hmN, hηpos, ⟨hWV, hV5, hq1V, hq2V, hq3V, hnc, hWweb,
    focal_pencils_disjoint hne12 (fun p hp => (hWweb p hp).1),
    focal_pencils_disjoint hne23 (fun p hp => (hWweb p hp).2.1),
    focal_pencils_disjoint hne31 (fun p hp => (hWweb p hp).2.2.1),
    hpencil q1 hq1V (hqW q1 (Or.inl rfl)) (fun p hp => (hWweb p hp).2.2.2.1),
    hpencil q2 hq2V (hqW q2 (Or.inr (Or.inl rfl))) (fun p hp => (hWweb p hp).2.2.2.2.1),
    hpencil q3 hq3V (hqW q3 (Or.inr (Or.inr rfl))) (fun p hp => (hWweb p hp).2.2.2.2.2),
    ?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨A, hA, hAL⟩ := hVdeg p (hWV hp)
    exact ⟨A, (mul_le_mul_of_nonneg_right hηδ hm0).trans hA, hAL⟩
  · -- (3η)^(2k-1) m^6 = (δ^(2k-1) m^2)^3 ≥ 1
    rw [hexp]
    have hkey : 1 ≤ δ ^ (2 * j + 3) * (m : ℝ) ^ 2 := by
      have h2 : 1 ≤ (δ ^ (j + 2) * n) ^ 2 := one_le_pow₀ hi
      have : (δ ^ (j + 2) * n) ^ 2 = δ ^ (2 * j + 3) * (δ * (n : ℝ) ^ 2) := by ring
      have h3 : δ ^ (2 * j + 3) * (6 * δ * (n : ℝ) ^ 2) ≤ δ ^ (2 * j + 3) * (m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hVsize (by positivity)
      have h4 : 0 ≤ δ ^ (2 * j + 3) * (δ * (n : ℝ) ^ 2) := by positivity
      nlinarith
    have : (3 * η) ^ (2 * j + 3) * (m : ℝ) ^ 6 = (δ ^ (2 * j + 3) * (m : ℝ) ^ 2) ^ 3 := by
      rw [hη]; ring
    rw [this]
    exact one_le_pow₀ hkey
  · rw [hη]; linarith

end OMA.Erdos101FocalSharp
