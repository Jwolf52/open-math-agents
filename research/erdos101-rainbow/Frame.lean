import FormalConjectures.ErdosProblems.«101»

/-! Standard-frame affine normalization of a focal triangle (H1 of the R5.H2 split, PR #46444). -/

namespace OMA.Erdos101Frame

open EuclideanGeometry
open scoped Classical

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

/-- The two edge vectors of a non-collinear triangle are linearly independent. -/
theorem edges_linIndep {q1 q2 q3 : ℝ²} (h : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²)) :
    LinearIndependent ℝ ![q2 - q1, q3 - q1] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_contra hne
  apply h
  by_cases ht : t = 0
  · have hs : s ≠ 0 := fun hs => hne ⟨hs, ht⟩
    rw [ht, zero_smul, add_zero] at hst
    have : q2 = q1 := by
      have := (smul_eq_zero.mp hst).resolve_left hs
      exact sub_eq_zero.mp this
    rw [this, Set.insert_eq_of_mem (Set.mem_insert _ _)]
    exact collinear_pair ℝ q1 q3
  · have hq3 : q3 ∈ line[ℝ, q1, q2] := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨-s / t, ?_⟩
      rw [AffineMap.lineMap_apply_module']
      have : q3 - q1 = (-s / t) • (q2 - q1) := by
        have h1 : t • (q3 - q1) = -(s • (q2 - q1)) := eq_neg_of_add_eq_zero_right hst
        rw [div_eq_inv_mul, mul_smul, neg_smul, ← h1, smul_smul, inv_mul_cancel₀ ht, one_smul]
      rw [← this]; abel
    have := collinear_insert_of_mem_affineSpan_pair hq3
    convert this using 1
    ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- The affine frame map sending `q1, q2, q3` to `0, e₀, e₁`. -/
noncomputable def frame {q1 q2 q3 : ℝ²} (h : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²)) :
    ℝ² ≃ᵃ[ℝ] ℝ² :=
  let b : Module.Basis (Fin 2) ℝ ℝ² :=
    basisOfLinearIndependentOfCardEqFinrank (edges_linIndep h) (by simp)
  (AffineEquiv.vaddConst ℝ q1).symm.trans
    (b.equivFun.trans (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.symm).toAffineEquiv

/-- `p - q1` decomposes along the edges with the frame coordinates. -/
theorem frame_decomp {q1 q2 q3 : ℝ²} (h : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²)) (p : ℝ²) :
    p - q1 = (frame h p) 0 • (q2 - q1) + (frame h p) 1 • (q3 - q1) := by
  set b : Module.Basis (Fin 2) ℝ ℝ² :=
    basisOfLinearIndependentOfCardEqFinrank (edges_linIndep h) (by simp) with hb
  have hsum := b.sum_equivFun (p - q1)
  rw [Fin.sum_univ_two] at hsum
  have h0 : b 0 = q2 - q1 := by
    rw [hb, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  have h1 : b 1 = q3 - q1 := by
    rw [hb, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  have hc : ∀ i, (frame h p) i = b.equivFun (p - q1) i := by
    intro i
    simp [frame, b, EuclideanSpace.equiv, vsub_eq_sub]
  rw [hc 0, hc 1, ← h0, ← h1]
  exact hsum.symm

theorem frame_coord1 {q1 q2 q3 : ℝ²} (h : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²)) {p : ℝ²}
    (hp : p ∉ line[ℝ, q1, q2]) : (frame h p) 1 ≠ 0 := by
  intro h0
  apply hp
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(frame h p) 0, ?_⟩
  have := frame_decomp h p
  rw [h0, zero_smul, add_zero] at this
  rw [AffineMap.lineMap_apply_module', ← this]; abel

theorem frame_coord0 {q1 q2 q3 : ℝ²} (h : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²)) {p : ℝ²}
    (hp : p ∉ line[ℝ, q3, q1]) : (frame h p) 0 ≠ 0 := by
  intro h0
  apply hp
  rw [Set.pair_comm, mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(frame h p) 1, ?_⟩
  have := frame_decomp h p
  rw [h0, zero_smul, zero_add] at this
  rw [AffineMap.lineMap_apply_module', ← this]; abel

theorem frame_coord_sum {q1 q2 q3 : ℝ²} (h : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²)) {p : ℝ²}
    (hp : p ∉ line[ℝ, q2, q3]) : (frame h p) 0 + (frame h p) 1 ≠ 1 := by
  intro h0
  apply hp
  rw [Set.pair_comm, mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(frame h p) 0, ?_⟩
  have hd := frame_decomp h p
  have h1 : (frame h p) 1 = 1 - (frame h p) 0 := by linarith
  rw [h1] at hd
  rw [AffineMap.lineMap_apply_module']
  have : p = q1 + ((frame h p) 0 • (q2 - q1) + (1 - (frame h p) 0) • (q3 - q1)) := by
    rw [← hd]; abel
  conv_rhs => rw [this]
  module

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

/-- **H1 of the R5.H2 split (PR #46444)**: standard-frame affine normalization. -/
theorem standard_frame :
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ V W : Finset ℝ², N ≤ V.card → W ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
      ∀ q1 q2 q3 : ℝ², q1 ∈ V → q2 ∈ V → q3 ∈ V →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
        (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
        η * (V.card : ℝ) ≤ W.card →
        ∃ V' W' : Finset ℝ², V'.card = V.card ∧ W' ⊆ V' ∧ NonCollinearFor 5 (V' : Set ℝ²) ∧
          η * (V'.card : ℝ) ≤ W'.card ∧
          (∀ p ∈ W', p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1) ∧
          (∀ p ∈ W', ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (V'.card : ℝ) ≤ A.card ∧
            ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V' : Set ℝ²)) := by
  intro η _hη
  refine ⟨0, ?_⟩
  intro V W _ hWV hV q1 q2 q3 _ _ _ hnc hside hdeg hW
  set T := frame hnc with hT
  have hcardV : (V.image T).card = V.card := Finset.card_image_of_injective _ T.injective
  have hcardW : (W.image T).card = W.card := Finset.card_image_of_injective _ T.injective
  refine ⟨V.image T, W.image T, hcardV, Finset.image_subset_image hWV, ?_, ?_, ?_, ?_⟩
  · intro A hA hfin h5 hcol
    set B := T.symm '' A
    have hBV : B ⊆ V := by
      rintro _ ⟨x, hx, rfl⟩
      have := hA hx
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at this
      obtain ⟨v, hv, rfl⟩ := this
      simpa using hv
    refine hV B hBV (hfin.image _) ?_ (collinear_image T.symm.toAffineMap hcol)
    rw [T.symm.injective.injOn.ncard_image, h5]
  · rw [hcardV, hcardW]; exact hW
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h12, h23, h31, -⟩ := hside x hx
    exact ⟨frame_coord0 hnc h31, frame_coord1 hnc h12, frame_coord_sum hnc h23⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨A, hA, hAL⟩ := hdeg x hx
    refine ⟨A.image (fun L => L.map T.toAffineMap), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (map_injective T), hcardV]; exact hA
    · intro L' hL'
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hL'
      obtain ⟨hxL, hL4⟩ := hAL L hL
      exact ⟨AffineSubspace.mem_map.mpr ⟨x, hxL, rfl⟩, map_four_line T V hL4⟩

end OMA.Erdos101Frame
