import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R1 (by @mattdorman)
-- Credit: @Jwolf52
-- Random 4-colouring (averaging over all colourings), then one pruning pass on the colour-0 part.
namespace OMA.Erdos101Rainbow

open Finset

/-- Colourings that are injective on a fixed finite set `s`: there are
`(card β).descFactorial |s| * (card β)^(card α - |s|)` of them. -/
theorem card_injOn {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (s : Finset α) :
    (univ.filter (fun c : α → β => Set.InjOn c (s : Set α))).card =
      (Fintype.card β).descFactorial s.card * Fintype.card β ^ (Fintype.card α - s.card) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun a : α => a ∈ s) (fun _ => β)
  have hinj : ∀ c : α → β, Set.InjOn c (s : Set α) ↔ Function.Injective (e c).1 := by
    intro c
    constructor
    · intro h x y hxy
      exact Subtype.ext (h x.2 y.2 hxy)
    · intro h x hx y hy hxy
      have := @h ⟨x, hx⟩ ⟨y, hy⟩ hxy
      exact congrArg Subtype.val this
  have hcard : (univ.filter (fun c : α → β => Set.InjOn c (s : Set α))).card =
      Fintype.card {f : ({a // a ∈ s} → β) × ({a // a ∉ s} → β) // Function.Injective f.1} := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    refine (Equiv.subtypeEquiv e ?_).trans (Equiv.refl _)
    intro c
    simp only [mem_filter, mem_univ, true_and]
    exact hinj c
  rw [hcard]
  have hprod : Fintype.card {f : ({a // a ∈ s} → β) × ({a // a ∉ s} → β) // Function.Injective f.1} =
      Fintype.card {f : {a // a ∈ s} → β // Function.Injective f} *
        Fintype.card ({a // a ∉ s} → β) := by
    rw [← Fintype.card_prod]
    apply Fintype.card_congr
    exact {
      toFun := fun f => (⟨f.1.1, f.2⟩, f.1.2)
      invFun := fun g => ⟨(g.1.1, g.2), g.1.2⟩
      left_inv := fun f => rfl
      right_inv := fun g => rfl }
  rw [hprod]
  have hemb : Fintype.card {f : {a // a ∈ s} → β // Function.Injective f} =
      Fintype.card ({a // a ∈ s} ↪ β) :=
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)
  rw [hemb, Fintype.card_embedding_eq, Fintype.card_fun]
  simp only [Fintype.card_coe]
  congr 2
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-- Averaging: for any family of 4-sets there is a 4-colouring under which at least
`24/256 = 3/32` of them are rainbow. -/
theorem exists_good_colouring {α ι : Type*} [Fintype α] [DecidableEq α] (I : Finset ι)
    (P : ι → Finset α) (hP : ∀ i ∈ I, (P i).card = 4) (h4 : 4 ≤ Fintype.card α) :
    ∃ c : α → Fin 4, 24 * I.card ≤ 256 * (I.filter (fun i => Set.InjOn c (P i : Set α))).card := by
  classical
  have hsum : ∑ c : α → Fin 4, (I.filter (fun i => Set.InjOn c (P i : Set α))).card =
      I.card * (24 * 4 ^ (Fintype.card α - 4)) := by
    simp_rw [card_filter]
    rw [Finset.sum_comm]
    rw [Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← card_filter, card_injOn, hP i hi]
    simp [Fintype.card_fin]
  have hpow : 4 ^ Fintype.card α = 256 * 4 ^ (Fintype.card α - 4) := by
    rw [show (256 : ℕ) = 4 ^ 4 by norm_num, ← pow_add]; congr 1; omega
  have hle : ∑ _c : α → Fin 4, 24 * I.card ≤
      ∑ c : α → Fin 4, 256 * (I.filter (fun i => Set.InjOn c (P i : Set α))).card := by
    have r1 : ∑ c : α → Fin 4, 256 * (I.filter (fun i => Set.InjOn c (P i : Set α))).card =
        256 * (I.card * (24 * 4 ^ (Fintype.card α - 4))) := by rw [← Finset.mul_sum, hsum]
    have r2 : ∑ _c : α → Fin 4, 24 * I.card = 4 ^ Fintype.card α * (24 * I.card) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
    rw [r1, r2, hpow]
    apply le_of_eq; ring
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
  exact ⟨c, hc⟩

/-- An injective colouring of a 4-set by `Fin 4` hits every colour exactly once. -/
theorem fiber_one {α : Type*} [DecidableEq α] (X : Finset α) (hX : X.card = 4) (c : α → Fin 4)
    (hc : Set.InjOn c (X : Set α)) (i : Fin 4) : (X.filter (fun x => c x = i)).card = 1 := by
  classical
  have him : (X.image c).card = 4 := by rw [card_image_of_injOn hc, hX]
  have huniv : X.image c = univ := eq_univ_of_card _ (by simpa using him)
  have hi : i ∈ X.image c := huniv ▸ mem_univ i
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  rw [card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hy, hcy⟩; exact hc hy hx hcy
  · rintro rfl; exact ⟨hx, rfl⟩


open EuclideanGeometry
open scoped Classical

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

/-- Rainbow extraction (hypothesis H1 of the R3.H2 split in PR #39800). -/
theorem rainbow_extraction :
  ∀ τ : ℝ, 0 < τ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ V : Finset ℝ²,
    N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    (∀ p ∈ V, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * (V.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
    ∃ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V ∧
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
      ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ^ 2 ≤ A.card ∧
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) ∧
        ∀ p ∈ V0, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card := by
  classical
  intro τ hτ
  refine ⟨3 * τ / 256, by positivity, 4, ?_⟩
  intro V hN _hcap hdeg
  set Ls := (four_lines_finite V).toFinset with hLs
  have memLs : ∀ L, L ∈ Ls ↔ L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L => by
    simp [Ls]
  have four : ∀ L ∈ Ls, (V.filter (fun p => p ∈ L)).card = 4 := fun L hL =>
    four_points ((memLs L).mp hL)
  -- double counting
  have hcount : τ * (V.card : ℝ) * V.card ≤ 4 * Ls.card := by
    have hswap : ∑ p ∈ V, (Ls.filter (fun L => p ∈ L)).card =
        ∑ L ∈ Ls, (V.filter (fun p => p ∈ L)).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hrhs : ∑ L ∈ Ls, (V.filter (fun p => p ∈ L)).card = 4 * Ls.card := by
      rw [Finset.sum_congr rfl four, Finset.sum_const, smul_eq_mul, mul_comm]
    have hp : ∀ p ∈ V, τ * (V.card : ℝ) ≤ (Ls.filter (fun L => p ∈ L)).card := by
      intro p hp
      obtain ⟨A, hA, hAL⟩ := hdeg p hp
      have hsub : A ⊆ Ls.filter (fun L => p ∈ L) := fun L hL =>
        Finset.mem_filter.mpr ⟨(memLs L).mpr (hAL L hL).2, (hAL L hL).1⟩
      exact hA.trans (by exact_mod_cast Finset.card_le_card hsub)
    have := Finset.sum_le_sum hp
    rw [Finset.sum_const, nsmul_eq_mul] at this
    have h2 : (∑ p ∈ V, ((Ls.filter (fun L => p ∈ L)).card : ℝ)) = 4 * Ls.card := by
      exact_mod_cast (hswap.trans hrhs)
    nlinarith
  -- colouring on the subtype of V
  let P : AffineSubspace ℝ ℝ² → Finset V := fun L => Finset.univ.filter (fun x : V => (x : ℝ²) ∈ L)
  have hPmap : ∀ L, (P L).map (Function.Embedding.subtype _) = V.filter (fun p => p ∈ L) := by
    intro L; ext p; simp [P, and_comm]
  have hPcard : ∀ L ∈ Ls, (P L).card = 4 := fun L hL => by
    rw [← Finset.card_map (Function.Embedding.subtype _), hPmap, four L hL]
  obtain ⟨c, hc⟩ := exists_good_colouring Ls P hPcard (by simp; omega)
  let col : ℝ² → Fin 4 := fun p => if h : p ∈ V then c ⟨p, h⟩ else 0
  set R := Ls.filter (fun L => Set.InjOn c (P L : Set V)) with hR
  let Vi : Fin 4 → Finset ℝ² := fun i => V.filter (fun p => col p = i)
  have key : ∀ L ∈ R, ∀ i, ((Vi i).filter (fun p => p ∈ L)).card = 1 := by
    intro L hL i
    obtain ⟨hL1, hinj⟩ := Finset.mem_filter.mp hL
    have hmap : (Vi i).filter (fun p => p ∈ L) =
        ((P L).filter (fun x => c x = i)).map (Function.Embedding.subtype _) := by
      ext p
      simp only [Vi, col, P, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨⟨hpV, hcol⟩, hpL⟩
        refine ⟨⟨p, hpV⟩, ⟨hpL, ?_⟩, rfl⟩
        simpa [hpV] using hcol
      · rintro ⟨x, ⟨hxL, hcx⟩, rfl⟩
        exact ⟨⟨x.2, by simp [x.2, hcx]⟩, hxL⟩
    rw [hmap, Finset.card_map]
    exact fiber_one _ (hPcard L hL1) c hinj i
  let deg : ℝ² → ℕ := fun p => (R.filter (fun L => p ∈ L)).card
  set t : ℝ := 3 * τ / 256 * V.card with ht
  let V0 := (Vi 0).filter (fun p => t ≤ deg p)
  let A := R.filter (fun L => ∀ p ∈ Vi 0, p ∈ L → t ≤ deg p)
  have hV0 : V0 ⊆ Vi 0 := Finset.filter_subset _ _
  have hVi : ∀ i, Vi i ⊆ V := fun i => Finset.filter_subset _ _
  have hdisj : ∀ i j, i ≠ j → Disjoint (Vi i) (Vi j) := by
    intro i j hij
    exact Finset.disjoint_filter.mpr (fun p _ h1 h2 => hij (h1.symm.trans h2))
  -- lines of `A` meet `V0` in their unique colour-0 point
  have hA0 : ∀ L ∈ A, (V0.filter (fun p => p ∈ L)) = (Vi 0).filter (fun p => p ∈ L) := by
    intro L hL
    obtain ⟨-, hgood⟩ := Finset.mem_filter.mp hL
    ext p
    simp only [V0, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hgood p h1 h2⟩, h2⟩
  -- size of A
  have hsplit : (A.card : ℝ) + (R.filter (fun L => ¬ ∀ p ∈ Vi 0, p ∈ L → t ≤ deg p)).card = R.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not _
  set low := (Vi 0).filter (fun q => ¬ t ≤ deg q) with hlow
  have hbad : (R.filter (fun L => ¬ ∀ p ∈ Vi 0, p ∈ L → t ≤ deg p)).card ≤
      ∑ q ∈ low, deg q := by
    refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
    intro L hL
    obtain ⟨hLR, hnot⟩ := Finset.mem_filter.mp hL
    push Not at hnot
    obtain ⟨q, hq, hqL, hqt⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, not_le.mpr hqt⟩,
      Finset.mem_filter.mpr ⟨hLR, hqL⟩⟩
  have hlowsum : (∑ q ∈ low, (deg q : ℝ)) ≤ low.card * t := by
    have := Finset.sum_le_sum (fun q (hq : q ∈ low) =>
      (not_le.mp (Finset.mem_filter.mp hq).2).le)
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hlowcard : (low.card : ℝ) ≤ V.card := by
    exact_mod_cast (Finset.card_le_card ((Finset.filter_subset _ _).trans (hVi 0)))
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hRc : 24 * (Ls.card : ℝ) ≤ 256 * R.card := by exact_mod_cast hc
  refine ⟨V0, Vi 1, Vi 2, Vi 3, hV0.trans (hVi 0), hVi 1, hVi 2, hVi 3,
    Finset.disjoint_of_subset_left hV0 (hdisj 0 1 (by decide)),
    Finset.disjoint_of_subset_left hV0 (hdisj 0 2 (by decide)),
    Finset.disjoint_of_subset_left hV0 (hdisj 0 3 (by decide)),
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide), A, ?_, ?_, ?_⟩
  · -- η |V|^2 ≤ |A|
    have hb : ((R.filter (fun L => ¬ ∀ p ∈ Vi 0, p ∈ L → t ≤ deg p)).card : ℝ) ≤ V.card * t := by
      have h1 : ((R.filter (fun L => ¬ ∀ p ∈ Vi 0, p ∈ L → t ≤ deg p)).card : ℝ) ≤
          ∑ q ∈ low, (deg q : ℝ) := by exact_mod_cast hbad
      nlinarith
    rw [ht] at hb
    nlinarith
  · intro L hL
    have hLR : L ∈ R := (Finset.mem_filter.mp hL).1
    refine ⟨(memLs L).mp (Finset.mem_filter.mp hLR).1, ?_, key L hLR 1, key L hLR 2, key L hLR 3⟩
    rw [hA0 L hL]; exact key L hLR 0
  · intro p hp
    obtain ⟨hp0, hpt⟩ := Finset.mem_filter.mp hp
    have heq : A.filter (fun L => p ∈ L) = R.filter (fun L => p ∈ L) := by
      ext L
      simp only [A, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, fun q hq hqL => ?_⟩, h2⟩
        have hone := key L h1 0
        rw [Finset.card_eq_one] at hone
        obtain ⟨a, ha⟩ := hone
        have hpa : p = a := by
          have : p ∈ (Vi 0).filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hp0, h2⟩
          rw [ha] at this; exact Finset.mem_singleton.mp this
        have hqa : q = a := by
          have : q ∈ (Vi 0).filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hq, hqL⟩
          rw [ha] at this; exact Finset.mem_singleton.mp this
        rw [hqa, ← hpa]; exact hpt
    rw [heq]
    exact hpt


end OMA.Erdos101Rainbow

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1.H1 := OMA.Erdos101Rainbow.rainbow_extraction
