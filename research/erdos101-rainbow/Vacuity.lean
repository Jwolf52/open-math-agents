import FormalConjectures.ErdosProblems.«101»

/-! The core `H2` of reduction `Erdos101.erdos_101.R5.H2.R1` (PR #46444) implies Erdős 101.

Its multiplicative-grid hypothesis is automatic: for any `W` take `A`, `B`, `C` to be the images
of `u ↦ u 0`, `u ↦ u 1 / u 0`, `u ↦ u 1`, which have at most `|W| ≤ |U|` elements. After a generic
translation all coordinates are nonzero. What remains is that in every five-free set few points
lie on linearly many four-point lines, which by double counting is `erdos_101` itself. -/

namespace OMA.Erdos101Vacuity

open EuclideanGeometry Filter Asymptotics
open scoped Classical

def H2core : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ,
    ∀ U W : Finset ℝ², N ≤ U.card → W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
      ∀ A B C : Finset ℝ, A.card ≤ U.card + 4 → B.card ≤ U.card + 4 → C.card ≤ U.card + 4 →
        (∀ u ∈ W, u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 0 ∈ A ∧ u 1 ∈ C ∧ (u 1 / u 0) ∈ B) →
        (∀ u ∈ W, ∃ Lset : Finset (AffineSubspace ℝ ℝ²), c * (U.card : ℝ) ≤ Lset.card ∧
          ∀ L ∈ Lset, u ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
        (W.card : ℝ) < c * (U.card : ℝ)


/-- Affine images of collinear sets are collinear. -/
theorem collinear_image {A : Set ℝ²} (f : ℝ² →ᵃ[ℝ] ℝ²) (h : Collinear ℝ A) :
    Collinear ℝ (f '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
  · rw [Set.image_empty]; exact collinear_empty ℝ _
  rw [collinear_iff_of_mem hp0] at h
  obtain ⟨v, hv⟩ := h
  rw [collinear_iff_of_mem (Set.mem_image_of_mem f hp0)]
  refine ⟨f.linear v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := hv p hp
  exact ⟨r, by rw [AffineMap.map_vadd, LinearMap.map_smul]⟩

/-- Transport of four-point lines along an affine equivalence. -/
theorem map_four_line (T : ℝ² ≃ᵃ[ℝ] ℝ²) (V : Finset ℝ²) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    L.map T.toAffineMap ∈ linesWithPointsFor 4 ((V.image T : Finset ℝ²) : Set ℝ²) := by
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hcount⟩ := hL
  refine ⟨⟨T a, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp ha)), T b,
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hb)),
    fun h => hab (T.injective h), ?_⟩, ?_⟩
  · rw [AffineSubspace.map_span, Set.image_pair]; rfl
  · have hset : (↑((affineSpan ℝ {a, b}).map T.toAffineMap) : Set ℝ²) ∩
        ((V.image T : Finset ℝ²) : Set ℝ²) = T '' ((affineSpan ℝ {a, b} : Set ℝ²) ∩ V) := by
      ext y
      simp only [Set.mem_inter_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        SetLike.mem_coe, AffineSubspace.mem_map]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, v, hv, hvx⟩
        have : v = x := T.injective hvx
        subst this
        exact ⟨v, ⟨hx, hv⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxV⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, x, hxV, rfl⟩
    rw [hset, T.injective.injOn.ncard_image]
    exact hcount

theorem map_injective (T : ℝ² ≃ᵃ[ℝ] ℝ²) :
    Function.Injective (fun L : AffineSubspace ℝ ℝ² => L.map T.toAffineMap) := by
  intro L M h
  have key : ∀ N : AffineSubspace ℝ ℝ², (N.map T.toAffineMap).map T.symm.toAffineMap = N := by
    intro N
    rw [AffineSubspace.map_map]
    have : (T.symm.toAffineMap.comp T.toAffineMap) = AffineMap.id ℝ ℝ² := by
      ext x; simp
    rw [this, AffineSubspace.map_id]
  have := congrArg (fun N => N.map T.symm.toAffineMap) h
  simp only at this
  rwa [key, key] at this

/-- Regularized focal-triangle three-web sparsity: no sufficiently large point set without
five collinear points admits a non-collinear focal triangle `(q1, q2, q3)` and a linear-sized
subset `W ⊆ V` off all three sides whose three focal pencils of four-point rays are pairwise
disjoint and linear-sized while every point of `W` retains linear four-point-line degree. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ V W : Finset ℝ², N ≤ V.card → W ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
      ∀ q1 q2 q3 : ℝ², q1 ∈ V → q2 ∈ V → q3 ∈ V →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
        Disjoint (W.image (fun p => line[ℝ, q1, p])) (W.image (fun p => line[ℝ, q2, p])) →
        Disjoint (W.image (fun p => line[ℝ, q2, p])) (W.image (fun p => line[ℝ, q3, p])) →
        Disjoint (W.image (fun p => line[ℝ, q3, p])) (W.image (fun p => line[ℝ, q1, p])) →
        η * (V.card : ℝ) ≤ (W.image (fun p => line[ℝ, q1, p])).card →
        η * (V.card : ℝ) ≤ (W.image (fun p => line[ℝ, q2, p])).card →
        η * (V.card : ℝ) ≤ (W.image (fun p => line[ℝ, q3, p])).card →
        (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
        (W.card : ℝ) < η * (V.card : ℝ)

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

/-- Distinct four-point lines through a point `p ∈ S` partition triples among `S \ {p}`. -/
lemma pencil_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p : ℝ²} (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_through (hA L hLA) hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_through (hA M hMA) hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard (L) (hL : L ∈ pencil) : (others L).card = 3 := by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_points (hA L hLA)]
  have hsub : pencil.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  calc
    3 * pencil.card = ∑ L ∈ pencil, (others L).card := by
      simp [Finset.sum_congr rfl hcard, mul_comm]
    _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hp


/-- `H2core` gives the quantitative `o(n²)` bound for every large five-free set. -/
theorem configuration_bound (h2 : H2core) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      ((linesWithPointsFor 4 (T : Set ℝ²)).ncard : ℝ) ≤ ε * (T.card : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := h2 ε hε
  refine ⟨N + 1, ?_⟩
  intro T hTN hT5
  by_contra hcon
  push Not at hcon
  set n := T.card with hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set Ls := (four_lines_finite T).toFinset with hLs
  have memLs : ∀ L, L ∈ Ls ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²) := fun L => by simp [Ls]
  have hLcard : (linesWithPointsFor 4 (T : Set ℝ²)).ncard = Ls.card :=
    Set.ncard_eq_toFinset_card _ (four_lines_finite T)
  set deg : ℝ² → ℕ := fun p => (Ls.filter (fun L => p ∈ L)).card with hdeg
  -- double counting
  have hsum : ∑ p ∈ T, deg p = 4 * Ls.card := by
    have : ∑ p ∈ T, deg p = ∑ L ∈ Ls, (T.filter (fun p => p ∈ L)).card := by
      simp_rw [hdeg, Finset.card_filter]; exact Finset.sum_comm
    rw [this, Finset.sum_congr rfl (fun L hL => four_points ((memLs L).mp hL)), Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hdegle : ∀ p ∈ T, (3 : ℝ) * deg p ≤ n := by
    intro p hp
    have := pencil_bound (S := T) (A := Ls) (fun L hL => (memLs L).mp hL) hp
    have h' : 3 * deg p ≤ n := by simp only [hdeg]; omega
    exact_mod_cast h'
  set W := T.filter (fun p => 2 * ε * n ≤ deg p) with hW
  have hWbig : 6 * ε * n < W.card := by
    have hsplit : (∑ p ∈ T, (deg p : ℝ)) =
        (∑ p ∈ W, (deg p : ℝ)) + ∑ p ∈ T.filter (fun p => ¬ (2 * ε * n ≤ deg p)), (deg p : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h1 : (∑ p ∈ W, (deg p : ℝ)) ≤ W.card * (n / 3) := by
      have := Finset.sum_le_sum (fun p (hp : p ∈ W) =>
        show (deg p : ℝ) ≤ n / 3 by have := hdegle p (Finset.mem_filter.mp hp).1; linarith)
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have h2' : (∑ p ∈ T.filter (fun p => ¬ (2 * ε * n ≤ deg p)), (deg p : ℝ)) ≤ n * (2 * ε * n) := by
      have := Finset.sum_le_sum (fun p (hp : p ∈ T.filter (fun p => ¬ (2 * ε * n ≤ deg p))) =>
        (not_le.mp (Finset.mem_filter.mp hp).2).le)
      have hc : ((T.filter (fun p => ¬ (2 * ε * n ≤ deg p))).card : ℝ) ≤ n := by
        exact_mod_cast Finset.card_filter_le _ _
      have h3 : (∑ p ∈ T.filter (fun p => ¬ (2 * ε * n ≤ deg p)), (deg p : ℝ)) ≤
          ((T.filter (fun p => ¬ (2 * ε * n ≤ deg p))).card : ℝ) * (2 * ε * n) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using this
      exact h3.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    have hs : (∑ p ∈ T, (deg p : ℝ)) = 4 * Ls.card := by exact_mod_cast hsum
    rw [hLcard] at hcon
    nlinarith
  -- translate so that all coordinates are nonzero
  obtain ⟨t0, ht0⟩ := Infinite.exists_notMem_finset (T.image (fun p : ℝ² => -p 0))
  obtain ⟨t1, ht1⟩ := Infinite.exists_notMem_finset (T.image (fun p : ℝ² => -p 1))
  set t : ℝ² := WithLp.toLp 2 ![t0, t1] with ht
  set τ : ℝ² ≃ᵃ[ℝ] ℝ² := AffineEquiv.constVAdd ℝ ℝ² t with hτ
  have hτapp : ∀ x : ℝ², τ x = t + x := fun x => rfl
  have hcardT : (T.image τ).card = n := Finset.card_image_of_injective _ τ.injective
  have hcardW : (W.image τ).card = W.card := Finset.card_image_of_injective _ τ.injective
  have h5' : NonCollinearFor 5 ((T.image τ : Finset ℝ²) : Set ℝ²) := by
    intro A hA hfin h5 hcol
    set B := τ.symm '' A
    have hBT : B ⊆ T := by
      rintro _ ⟨x, hx, rfl⟩
      have := hA hx
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at this
      obtain ⟨v, hv, rfl⟩ := this
      simpa using hv
    refine hT5 B hBT (hfin.image _) ?_ (collinear_image τ.symm.toAffineMap hcol)
    rw [τ.symm.injective.injOn.ncard_image, h5]
  have hWT : W.image τ ⊆ T.image τ := Finset.image_subset_image (Finset.filter_subset _ _)
  have hlt := hN (T.image τ) (W.image τ) (by omega) hWT h5'
    ((W.image τ).image (fun u => u 0)) ((W.image τ).image (fun u => u 1 / u 0))
    ((W.image τ).image (fun u => u 1))
    ((Finset.card_image_le).trans ((Finset.card_le_card hWT).trans (by omega)))
    ((Finset.card_image_le).trans ((Finset.card_le_card hWT).trans (by omega)))
    ((Finset.card_image_le).trans ((Finset.card_le_card hWT).trans (by omega)))
    (by
      intro u hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      have hpT := (Finset.mem_filter.mp hp).1
      refine ⟨?_, ?_, Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hu,
        Finset.mem_image_of_mem _ hu⟩
      · rw [hτapp, PiLp.add_apply]
        intro h0
        apply ht0
        exact Finset.mem_image.mpr ⟨p, hpT, by simp [ht] at h0 ⊢; linarith⟩
      · rw [hτapp, PiLp.add_apply]
        intro h0
        apply ht1
        exact Finset.mem_image.mpr ⟨p, hpT, by simp [ht] at h0 ⊢; linarith⟩)
    (by
      intro u hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hpT, hpdeg⟩ := Finset.mem_filter.mp hp
      refine ⟨(Ls.filter (fun L => p ∈ L)).image (fun L => L.map τ.toAffineMap), ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (map_injective τ), hcardT]
        have : ε * (n : ℝ) ≤ 2 * ε * n := by nlinarith
        exact this.trans hpdeg
      · intro L' hL'
        obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hL'
        obtain ⟨hLs, hpL⟩ := Finset.mem_filter.mp hL
        exact ⟨AffineSubspace.mem_map.mpr ⟨p, hpL, rfl⟩, map_four_line τ T ((memLs L).mp hLs)⟩)
  rw [hcardT, hcardW] at hlt
  nlinarith

/-- **`H2` of `Erdos101.erdos_101.R5.H2.R1` implies Erdős 101.** So that step is at least as
hard as the original problem. -/
theorem h2core_implies_erdos_101 (h2 : H2core) : type_of% @Erdos101.erdos_101 := by
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨N, hbound⟩ := configuration_bound h2 ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hmax : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    apply csSup_le'
    rintro b ⟨S, hcard, hfin, hS, rfl⟩
    let T := hfin.toFinset
    have he : (T : Set ℝ²) = S := hfin.coe_toFinset
    have hTcard : T.card = n := (Set.ncard_eq_toFinset_card S hfin).symm.trans hcard
    apply Nat.le_floor
    have h := hbound T (hTcard ▸ hn) (he ▸ hS)
    simpa only [he, hTcard] using h
  exact (Nat.cast_le.mpr hmax).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))

/-- The number of four-point lines is at most `|S|²`. -/
theorem four_lines_ncard_le (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card ^ 2 := by
  have hsub : linesWithPointsFor 4 (S : Set ℝ²) ⊆
      ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2]) : Finset (AffineSubspace ℝ ℝ²)) := by
    rintro L ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)
  calc (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ ((S ×ˢ S).image _).card := by
        rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ ≤ (S ×ˢ S).card := Finset.card_image_le
    _ = S.card ^ 2 := by rw [Finset.card_product, sq]

/-- Conversely, Erdős 101 implies `H2core`. Together: `H2core ↔ erdos_101`. -/
theorem erdos_101_implies_h2core (h : type_of% @Erdos101.erdos_101) : H2core := by
  intro c hc
  have hb := h.bound (show 0 < c ^ 2 / 8 by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
  refine ⟨N + 1, ?_⟩
  intro U W hUN hWU hU5 A B C _ _ _ _ hdeg
  set n := U.card with hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- t₄(U) ≤ (c²/8) n²
  have hmax : ((linesWithPointsFor 4 (U : Set ℝ²)).ncard : ℝ) ≤ c ^ 2 / 8 * (n : ℝ) ^ 2 := by
    have h1 := hN n (by omega)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at h1
    have hle : (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤ Erdos101.numLinesWithFourPointMax n := by
      apply le_csSup
      · refine ⟨n ^ 2, ?_⟩
        rintro b ⟨S, hcard, hfin, -, rfl⟩
        have := four_lines_ncard_le hfin.toFinset
        rwa [hfin.coe_toFinset, ← Set.ncard_eq_toFinset_card S hfin, hcard] at this
      · exact ⟨U, Set.ncard_coe_finset U, U.finite_toSet, hU5, rfl⟩
    exact (Nat.cast_le.mpr hle).trans h1
  set Ls := (four_lines_finite U).toFinset with hLs
  have memLs : ∀ L, L ∈ Ls ↔ L ∈ linesWithPointsFor 4 (U : Set ℝ²) := fun L => by simp [Ls]
  have hLcard : (linesWithPointsFor 4 (U : Set ℝ²)).ncard = Ls.card :=
    Set.ncard_eq_toFinset_card _ (four_lines_finite U)
  -- Σ_{W} deg ≤ 4 |Ls|
  have hsumW : ∑ p ∈ W, (Ls.filter (fun L => p ∈ L)).card ≤ 4 * Ls.card := by
    calc ∑ p ∈ W, (Ls.filter (fun L => p ∈ L)).card ≤ ∑ p ∈ U, (Ls.filter (fun L => p ∈ L)).card :=
          Finset.sum_le_sum_of_subset hWU
      _ = ∑ L ∈ Ls, (U.filter (fun p => p ∈ L)).card := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = 4 * Ls.card := by
          rw [Finset.sum_congr rfl (fun L hL => four_points ((memLs L).mp hL)), Finset.sum_const,
            smul_eq_mul, mul_comm]
  have hdegW : ∀ p ∈ W, c * (n : ℝ) ≤ (Ls.filter (fun L => p ∈ L)).card := by
    intro p hp
    obtain ⟨Lset, hcard, hL⟩ := hdeg p hp
    have hsub : Lset ⊆ Ls.filter (fun L => p ∈ L) := fun L hLm =>
      Finset.mem_filter.mpr ⟨(memLs L).mpr (hL L hLm).2, (hL L hLm).1⟩
    exact hcard.trans (by exact_mod_cast Finset.card_le_card hsub)
  have h1 : (W.card : ℝ) * (c * n) ≤ 4 * Ls.card := by
    have := Finset.sum_le_sum hdegW
    simp only [Finset.sum_const, nsmul_eq_mul] at this
    have h2 : (∑ p ∈ W, ((Ls.filter (fun L => p ∈ L)).card : ℝ)) ≤ 4 * Ls.card := by
      exact_mod_cast hsumW
    linarith
  rw [hLcard] at hmax
  have h3 : (W.card : ℝ) * (c * n) ≤ c ^ 2 / 2 * (n : ℝ) ^ 2 := by linarith
  have h4 : (W.card : ℝ) ≤ c / 2 * n := by
    have hcn : 0 < c * n := by positivity
    have : (W.card : ℝ) * (c * n) ≤ (c / 2 * n) * (c * n) := by nlinarith
    exact le_of_mul_le_mul_right this hcn
  nlinarith

/-- **The core of `Erdos101.erdos_101.R5.H2.R1` is equivalent to Erdős 101.** -/
theorem h2core_iff_erdos_101 : H2core ↔ type_of% @Erdos101.erdos_101 :=
  ⟨h2core_implies_erdos_101, erdos_101_implies_h2core⟩

end OMA.Erdos101Vacuity
