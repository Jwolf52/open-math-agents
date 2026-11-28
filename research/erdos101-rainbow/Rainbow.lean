import FormalConjectures.ErdosProblems.«101»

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

/-- Dense rainbow family (hypothesis H1 of the R2.H1 split in PR #40245). -/
theorem rainbow_dense :
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    ∃ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S ∧ V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
      ∃ A : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A.card ∧
        ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1 := by
  classical
  intro δ hδ
  refine ⟨3 * δ / 32, by positivity, 4, ?_⟩
  intro S hN _hcap hdense
  set Ls := (four_lines_finite S).toFinset with hLs
  have memLs : ∀ L, L ∈ Ls ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L => by simp [Ls]
  have four : ∀ L ∈ Ls, (S.filter (fun p => p ∈ L)).card = 4 := fun L hL =>
    four_points ((memLs L).mp hL)
  have hcardLs : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = Ls.card :=
    Set.ncard_eq_toFinset_card _ (four_lines_finite S)
  let P : AffineSubspace ℝ ℝ² → Finset S := fun L => Finset.univ.filter (fun x : S => (x : ℝ²) ∈ L)
  have hPmap : ∀ L, (P L).map (Function.Embedding.subtype _) = S.filter (fun p => p ∈ L) := by
    intro L; ext p; simp [P, and_comm]
  have hPcard : ∀ L ∈ Ls, (P L).card = 4 := fun L hL => by
    rw [← Finset.card_map (Function.Embedding.subtype _), hPmap, four L hL]
  obtain ⟨c, hc⟩ := exists_good_colouring Ls P hPcard (by simp; omega)
  let col : ℝ² → Fin 4 := fun p => if h : p ∈ S then c ⟨p, h⟩ else 0
  set R := Ls.filter (fun L => Set.InjOn c (P L : Set S)) with hR
  let Vi : Fin 4 → Finset ℝ² := fun i => S.filter (fun p => col p = i)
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
  have hVi : ∀ i, Vi i ⊆ S := fun i => Finset.filter_subset _ _
  have hdisj : ∀ i j, i ≠ j → Disjoint (Vi i) (Vi j) := by
    intro i j hij
    exact Finset.disjoint_filter.mpr (fun p _ h1 h2 => hij (h1.symm.trans h2))
  have hRc : 24 * (Ls.card : ℝ) ≤ 256 * R.card := by exact_mod_cast hc
  refine ⟨Vi 0, Vi 1, Vi 2, Vi 3, hVi 0, hVi 1, hVi 2, hVi 3,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 0 3 (by decide),
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide), R, ?_, ?_⟩
  · rw [hcardLs] at hdense
    nlinarith
  · intro L hL
    exact ⟨(memLs L).mp (Finset.mem_filter.mp hL).1, key L hL 0, key L hL 1, key L hL 2, key L hL 3⟩

/-- Iterated pruning: repeatedly delete a point of degree `< t` together with its lines.
The survivors all have degree `≥ t`, and at most `t` lines are lost per deleted point. -/
theorem prune {α β : Type*} [DecidableEq α] (pts : Finset α) (R : Finset β) (mem : β → α → Prop)
    [∀ L p, Decidable (mem L p)] (t : ℝ) :
    ∀ P : Finset α, P ⊆ pts →
      (R.card : ℝ) - t * (pts \ P).card ≤ (R.filter (fun L => ∀ p ∈ pts, mem L p → p ∈ P)).card →
      ∃ Q ⊆ P, (R.card : ℝ) - t * (pts \ Q).card ≤
          (R.filter (fun L => ∀ p ∈ pts, mem L p → p ∈ Q)).card ∧
        ∀ p ∈ Q, t ≤ ((R.filter (fun L => ∀ p ∈ pts, mem L p → p ∈ Q)).filter
          (fun L => mem L p)).card := by
  intro P
  induction P using Finset.strongInduction with
  | H P ih =>
    intro hP hinv
    set A := R.filter (fun L => ∀ p ∈ pts, mem L p → p ∈ P) with hA
    by_cases hall : ∀ p ∈ P, t ≤ (A.filter (fun L => mem L p)).card
    · exact ⟨P, subset_refl _, hinv, hall⟩
    · push Not at hall
      obtain ⟨p, hp, hlow⟩ := hall
      have hsub : P.erase p ⊂ P := Finset.erase_ssubset hp
      obtain ⟨Q, hQ, h1, h2⟩ := ih (P.erase p) hsub ((Finset.erase_subset _ _).trans hP) (by
        have hA' : R.filter (fun L => ∀ q ∈ pts, mem L q → q ∈ P.erase p) =
            A.filter (fun L => ¬ mem L p) := by
          ext L
          simp only [A, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hLR, hL⟩
            refine ⟨⟨hLR, fun q hq hqL => (hL q hq hqL).2⟩, fun hpL => ?_⟩
            exact (hL p (hP hp) hpL).1 rfl
          · rintro ⟨⟨hLR, hL⟩, hnp⟩
            refine ⟨hLR, fun q hq hqL => ⟨?_, hL q hq hqL⟩⟩
            rintro rfl; exact hnp hqL
        rw [hA']
        have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun L => mem L p)
        have hsd : (pts \ P.erase p).card = (pts \ P).card + 1 := by
          have : pts \ P.erase p = insert p (pts \ P) := by
            ext q; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hq, hn⟩
              by_cases hqp : q = p
              · exact Or.inl hqp
              · exact Or.inr ⟨hq, fun h => hn ⟨hqp, h⟩⟩
            · rintro (rfl | ⟨hq, hn⟩)
              · exact ⟨hP hp, fun h => h.1 rfl⟩
              · exact ⟨hq, fun h => hn h.2⟩
          rw [this, Finset.card_insert_of_notMem (fun h => (Finset.mem_sdiff.mp h).2 hp)]
        have hs : ((A.filter (fun L => mem L p)).card : ℝ) +
            (A.filter (fun L => ¬ mem L p)).card = A.card := by exact_mod_cast hsplit
        rw [hsd]; push_cast
        linarith)
      exact ⟨Q, hQ.trans (Finset.erase_subset _ _), h1, h2⟩

/-- Rainbow extraction with minimum degree in all four parts (hypothesis H1 of R4, PR #40595). -/
theorem rainbow_mindeg :
  ∀ τ : ℝ, 0 < τ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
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
          ∀ p ∈ V0 ∪ V1 ∪ V2 ∪ V3, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card := by
  classical
  intro τ hτ
  refine ⟨3 * τ / 256, by positivity, 4, ?_⟩
  intro V hN _hcap hdeg
  set Ls := (four_lines_finite V).toFinset with hLs
  have memLs : ∀ L, L ∈ Ls ↔ L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L => by simp [Ls]
  have four : ∀ L ∈ Ls, (V.filter (fun p => p ∈ L)).card = 4 := fun L hL =>
    four_points ((memLs L).mp hL)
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
  have hRc : 24 * (Ls.card : ℝ) ≤ 256 * R.card := by exact_mod_cast hc
  set t : ℝ := 3 * τ / 256 * V.card with ht
  have hstart : R.filter (fun L => ∀ p ∈ V, p ∈ L → p ∈ V) = R :=
    Finset.filter_true_of_mem (fun L _ p hp _ => hp)
  obtain ⟨Q, hQV, hsize, hQdeg⟩ := prune V R (fun L p => p ∈ L) t V (subset_refl _)
    (by rw [hstart]; simp)
  set A := R.filter (fun L => ∀ p ∈ V, p ∈ L → p ∈ Q) with hA
  let W : Fin 4 → Finset ℝ² := fun i => (Vi i).filter (fun p => p ∈ Q)
  have hW : ∀ i, W i ⊆ V := fun i => (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr (fun p hpi hpj => hij ?_)
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpi).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpj).1).2
    exact h1.symm.trans h2
  have hWL : ∀ L ∈ A, ∀ i, (W i).filter (fun p => p ∈ L) = (Vi i).filter (fun p => p ∈ L) := by
    intro L hL i
    obtain ⟨-, hall⟩ := Finset.mem_filter.mp hL
    ext p
    simp only [W, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hall p (Finset.mem_filter.mp h1).1 h2⟩, h2⟩
  have hsd : ((V \ Q).card : ℝ) ≤ V.card := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  refine ⟨W 0, W 1, W 2, W 3, hW 0, hW 1, hW 2, hW 3,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 0 3 (by decide),
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide), A, ?_, ?_, ?_⟩
  · have : (R.card : ℝ) - t * V.card ≤ A.card := by nlinarith
    rw [ht] at this
    nlinarith
  · intro L hL
    have hLR : L ∈ R := (Finset.mem_filter.mp hL).1
    refine ⟨(memLs L).mp (Finset.mem_filter.mp hLR).1, ?_, ?_, ?_, ?_⟩ <;>
      rw [hWL L hL] <;> exact key L hLR _
  · intro p hp
    have hpQ : p ∈ Q := by
      simp only [Finset.mem_union] at hp
      rcases hp with ((h | h) | h) | h <;> exact (Finset.mem_filter.mp h).2
    exact hQdeg p hpQ

/-- Choose the unique point of a part on a line, as an element of `S`. -/
theorem exists_unique_pt {S W : Finset ℝ²} (hW : W ⊆ S) {L : AffineSubspace ℝ ℝ²}
    (h : (W.filter (fun p => p ∈ L)).card = 1) : ∃ x : S, (x : ℝ²) ∈ W ∧ (x : ℝ²) ∈ L := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have hm : a ∈ W.filter (fun p => p ∈ L) := ha ▸ Finset.mem_singleton_self a
  obtain ⟨haW, haL⟩ := Finset.mem_filter.mp hm
  exact ⟨⟨a, hW haW⟩, haW, haL⟩

/-- Tripartite line-injective triples (hypothesis H1 of the split in PR #40837). -/
theorem rainbow_triples :
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    ∃ S1 S2 S3 : Finset ℝ²,
      S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 ∧
      ∃ T : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧
        (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        ∀ e ∈ T, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
  classical
  intro δ hδ
  obtain ⟨ρ, hρ, N, hN⟩ := rainbow_dense δ hδ
  refine ⟨ρ, hρ, N, ?_⟩
  intro S hS hcap hdense
  rcases S.eq_empty_or_nonempty with hS0 | ⟨s0, hs0⟩
  · subst hS0
    refine ⟨∅, ∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp, ∅, by simp, by simp, by simp⟩
  haveI : Nonempty S := ⟨⟨s0, hs0⟩⟩
  obtain ⟨V0, V1, V2, V3, h0, h1, h2, h3, d01, d02, d03, d12, d13, d23, A, hA, hL⟩ :=
    hN S hS hcap hdense
  have pick : ∀ L ∈ A, ∃ x y z : S, ((x : ℝ²) ∈ V1 ∧ (x : ℝ²) ∈ L) ∧
      ((y : ℝ²) ∈ V2 ∧ (y : ℝ²) ∈ L) ∧ ((z : ℝ²) ∈ V3 ∧ (z : ℝ²) ∈ L) := by
    intro L hLA
    obtain ⟨-, -, k1, k2, k3⟩ := hL L hLA
    obtain ⟨x, hx⟩ := exists_unique_pt h1 k1
    obtain ⟨y, hy⟩ := exists_unique_pt h2 k2
    obtain ⟨z, hz⟩ := exists_unique_pt h3 k3
    exact ⟨x, y, z, hx, hy, hz⟩
  let f : AffineSubspace ℝ ℝ² → S × S × S := fun L =>
    if h : L ∈ A then
      ((pick L h).choose, (pick L h).choose_spec.choose, (pick L h).choose_spec.choose_spec.choose)
    else (Classical.arbitrary _)
  have fspec : ∀ L ∈ A, ((f L).1 : ℝ²) ∈ V1 ∧ ((f L).1 : ℝ²) ∈ L ∧ ((f L).2.1 : ℝ²) ∈ V2 ∧
      ((f L).2.1 : ℝ²) ∈ L ∧ ((f L).2.2 : ℝ²) ∈ V3 ∧ ((f L).2.2 : ℝ²) ∈ L := by
    intro L hLA
    simp only [f, dif_pos hLA]
    obtain ⟨hx, hy, hz⟩ := (pick L hLA).choose_spec.choose_spec.choose_spec
    exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩
  have hne : ∀ L ∈ A, ((f L).1 : ℝ²) ≠ ((f L).2.1 : ℝ²) := by
    intro L hLA heq
    obtain ⟨a1, -, a2, -⟩ := fspec L hLA
    exact Finset.disjoint_left.mp d12 a1 (heq ▸ a2)
  have hline : ∀ L ∈ A, line[ℝ, ((f L).1 : ℝ²), ((f L).2.1 : ℝ²)] = L := by
    intro L hLA
    obtain ⟨-, b1, -, b2, -⟩ := fspec L hLA
    obtain ⟨⟨p, -, q, -, -, rfl⟩, -⟩ := (hL L hLA).1
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne b1 b2 (hne _ hLA)
  have finj : Set.InjOn f (A : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hLA M hMA hLM
    rw [← hline L hLA, ← hline M hMA, hLM]
  refine ⟨V1, V2, V3, h1, h2, h3, d12, d13, d23, A.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn finj]; exact hA
  · rintro _ he _ he' heq
    obtain ⟨L, hLA, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨M, hMA, rfl⟩ := Finset.mem_image.mp he'
    simp only at heq
    rw [hline L hLA, hline M hMA] at heq
    rw [heq]
  · intro e he
    obtain ⟨L, hLA, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a1, -, a2, -, a3, a4⟩ := fspec L hLA
    rw [hline L hLA]
    exact ⟨a1, a2, a3, (hL L hLA).1, a4⟩

/-- Among colourings injective on `s`, exactly a quarter send a fixed `x ∈ s` to colour `0`. -/
theorem card_injOn_fix {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (x : α) :
    4 * (univ.filter (fun c : α → Fin 4 => Set.InjOn c (s : Set α) ∧ c x = 0)).card =
      (univ.filter (fun c : α → Fin 4 => Set.InjOn c (s : Set α))).card := by
  classical
  set F : Fin 4 → Finset (α → Fin 4) := fun k =>
    univ.filter (fun c : α → Fin 4 => Set.InjOn c (s : Set α) ∧ c x = k) with hF
  have hk : ∀ k, (F k).card = (F 0).card := by
    intro k
    apply Finset.card_nbij' (fun c => (Equiv.swap 0 k) ∘ c) (fun c => (Equiv.swap 0 k) ∘ c)
    · intro c hc
      simp only [F, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
      refine ⟨(Equiv.injective _).comp_injOn hc.1, ?_⟩
      simp [hc.2]
    · intro c hc
      simp only [F, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
      refine ⟨(Equiv.injective _).comp_injOn hc.1, ?_⟩
      simp [hc.2]
    · intro c _; funext a; simp
    · intro c _; funext a; simp
  have hsum : (univ.filter (fun c : α → Fin 4 => Set.InjOn c (s : Set α))).card =
      ∑ k : Fin 4, (F k).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun c : α → Fin 4 => c x) (t := univ)
      (fun _ _ => mem_univ _)]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    ext c
    simp [F, and_comm]
  rw [hsum, Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Averaging with a marked point: some colouring makes at least `6/256` of the 4-sets
rainbow with their marked point coloured `0`. -/
theorem exists_good_colouring_fix {α ι : Type*} [Fintype α] [DecidableEq α] (I : Finset ι)
    (P : ι → Finset α) (x : ι → α) (hP : ∀ i ∈ I, (P i).card = 4) (h4 : 4 ≤ Fintype.card α) :
    ∃ c : α → Fin 4, 6 * I.card ≤
      256 * (I.filter (fun i => Set.InjOn c (P i : Set α) ∧ c (x i) = 0)).card := by
  classical
  have hone : ∀ i ∈ I, (univ.filter (fun c : α → Fin 4 => Set.InjOn c (P i : Set α) ∧
      c (x i) = 0)).card = 6 * 4 ^ (Fintype.card α - 4) := by
    intro i hi
    have h := card_injOn_fix (P i) (x i)
    rw [card_injOn, hP i hi, Fintype.card_fin] at h
    have : (4 : ℕ).descFactorial 4 = 24 := by decide
    rw [this] at h
    omega
  have hsum : ∑ c : α → Fin 4, (I.filter (fun i => Set.InjOn c (P i : Set α) ∧ c (x i) = 0)).card =
      I.card * (6 * 4 ^ (Fintype.card α - 4)) := by
    simp_rw [card_filter]
    rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← card_filter, hone i hi]
  have hpow : 4 ^ Fintype.card α = 256 * 4 ^ (Fintype.card α - 4) := by
    rw [show (256 : ℕ) = 4 ^ 4 by norm_num, ← pow_add]; congr 1; omega
  have hle : ∑ _c : α → Fin 4, 6 * I.card ≤
      ∑ c : α → Fin 4, 256 * (I.filter (fun i => Set.InjOn c (P i : Set α) ∧ c (x i) = 0)).card := by
    have r1 : ∑ c : α → Fin 4, 256 * (I.filter (fun i => Set.InjOn c (P i : Set α) ∧
        c (x i) = 0)).card = 256 * (I.card * (6 * 4 ^ (Fintype.card α - 4))) := by
      rw [← Finset.mul_sum, hsum]
    have r2 : ∑ _c : α → Fin 4, 6 * I.card = 4 ^ Fintype.card α * (6 * I.card) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
    rw [r1, r2, hpow]
    apply le_of_eq; ring
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
  exact ⟨c, hc⟩

/-- Rainbow extraction with the first part inside `T` (hypothesis H1 of R1.H1.R2, PR #40105). -/
theorem rainbow_marked :
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ) ^ 2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∃ p ∈ T, p ∈ L) →
      ∃ V0 V1 V2 V3 : Finset ℝ², V0 ⊆ T ∧ V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
        Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
        Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
        ∃ B ⊆ A, η * (S.card : ℝ) ^ 2 ≤ B.card ∧
          ∀ L ∈ B, (V0.filter (fun p => p ∈ L)).card = 1 ∧
            (V1.filter (fun p => p ∈ L)).card = 1 ∧
            (V2.filter (fun p => p ∈ L)).card = 1 ∧
            (V3.filter (fun p => p ∈ L)).card = 1 := by
  classical
  intro δ hδ
  refine ⟨3 * δ / 128, by positivity, 4, ?_⟩
  intro S T hN hTS _hcap A hA hAL
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s0, hs0⟩ := hSne
  have four : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := fun L hL => four_points (hAL L hL).1
  let P : AffineSubspace ℝ ℝ² → Finset S := fun L => Finset.univ.filter (fun x : S => (x : ℝ²) ∈ L)
  have hPmap : ∀ L, (P L).map (Function.Embedding.subtype _) = S.filter (fun p => p ∈ L) := by
    intro L; ext p; simp [P, and_comm]
  have hPcard : ∀ L ∈ A, (P L).card = 4 := fun L hL => by
    rw [← Finset.card_map (Function.Embedding.subtype _), hPmap, four L hL]
  let xL : AffineSubspace ℝ ℝ² → S := fun L =>
    if h : ∃ p ∈ T, p ∈ L then ⟨h.choose, hTS h.choose_spec.1⟩ else ⟨s0, hs0⟩
  have hxL : ∀ L ∈ A, (xL L : ℝ²) ∈ T ∧ (xL L : ℝ²) ∈ L := by
    intro L hL
    have h := (hAL L hL).2
    simp only [xL, dif_pos h]
    exact h.choose_spec
  obtain ⟨c, hc⟩ := exists_good_colouring_fix A P xL hPcard (by simp; omega)
  let col : ℝ² → Fin 4 := fun p => if h : p ∈ S then c ⟨p, h⟩ else 0
  set B := A.filter (fun L => Set.InjOn c (P L : Set S) ∧ c (xL L) = 0) with hB
  let Vi : Fin 4 → Finset ℝ² := fun i => S.filter (fun p => col p = i)
  have key : ∀ L ∈ B, ∀ i, ((Vi i).filter (fun p => p ∈ L)).card = 1 := by
    intro L hL i
    obtain ⟨hL1, hinj, -⟩ := Finset.mem_filter.mp hL
    have hmap : (Vi i).filter (fun p => p ∈ L) =
        ((P L).filter (fun x => c x = i)).map (Function.Embedding.subtype _) := by
      ext p
      simp only [Vi, col, P, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨⟨hpV, hcol⟩, hpL⟩
        refine ⟨⟨p, hpV⟩, ⟨hpL, ?_⟩, rfl⟩
        simpa [hpV] using hcol
      · rintro ⟨x, ⟨hxL', hcx⟩, rfl⟩
        exact ⟨⟨x.2, by simp [x.2, hcx]⟩, hxL'⟩
    rw [hmap, Finset.card_map]
    exact fiber_one _ (hPcard L hL1) c hinj i
  let V0 := (Vi 0).filter (fun p => p ∈ T)
  have hV0L : ∀ L ∈ B, V0.filter (fun p => p ∈ L) = (Vi 0).filter (fun p => p ∈ L) := by
    intro L hL
    obtain ⟨hLA, -, hc0⟩ := Finset.mem_filter.mp hL
    have hone := key L hL 0
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hone
    have hxmem : (xL L : ℝ²) ∈ (Vi 0).filter (fun p => p ∈ L) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(xL L).2, ?_⟩, (hxL L hLA).2⟩
      simp [col, (xL L).2, hc0]
    rw [ha] at hxmem
    have hxa : (xL L : ℝ²) = a := Finset.mem_singleton.mp hxmem
    ext p
    simp only [V0, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      have : p ∈ (Vi 0).filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨h1, h2⟩
      rw [ha] at this
      rw [Finset.mem_singleton.mp this, ← hxa]
      exact (hxL L hLA).1
  have hVi : ∀ i, Vi i ⊆ S := fun i => Finset.filter_subset _ _
  have hdisj : ∀ i j, i ≠ j → Disjoint (Vi i) (Vi j) := by
    intro i j hij
    exact Finset.disjoint_filter.mpr (fun p _ h1 h2 => hij (h1.symm.trans h2))
  have hV0 : V0 ⊆ Vi 0 := Finset.filter_subset _ _
  have hBc : 6 * (A.card : ℝ) ≤ 256 * B.card := by exact_mod_cast hc
  refine ⟨V0, Vi 1, Vi 2, Vi 3, fun p hp => (Finset.mem_filter.mp hp).2, hVi 1, hVi 2, hVi 3,
    Finset.disjoint_of_subset_left hV0 (hdisj 0 1 (by decide)),
    Finset.disjoint_of_subset_left hV0 (hdisj 0 2 (by decide)),
    Finset.disjoint_of_subset_left hV0 (hdisj 0 3 (by decide)),
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide), B,
    Finset.filter_subset _ _, ?_, ?_⟩
  · nlinarith
  · intro L hL
    refine ⟨?_, key L hL 1, key L hL 2, key L hL 3⟩
    rw [hV0L L hL]; exact key L hL 0

end OMA.Erdos101Rainbow
