import CoreP3Mod
import Fin2Mod
import OMAReductions.R_oeis_a000041_R1_H2_R2
import OMAReductions.R_oeis_a000041_R1_H2_R1

namespace A000041.E39
open Finset Classical

/-- If each term is at most the first term plus the sum of all earlier terms, then subset sums
leave gaps of at most the first term. -/
theorem net {v : ℕ → ℕ} {g : ℕ} (n : ℕ) (hc : ∀ k < n, v k ≤ g + ∑ i ∈ range k, v i) :
    ∀ t, t < g + ∑ i ∈ range n, v i → ∃ s ⊆ range n, ∑ i ∈ s, v i ≤ t ∧ t < ∑ i ∈ s, v i + g := by
  induction n with
  | zero => intro t ht; exact ⟨∅, by simp, by simp, by simpa using ht⟩
  | succ n ih =>
    intro t ht
    rw [sum_range_succ] at ht
    have ih' := ih fun k hk => hc k (by omega)
    by_cases h : t < g + ∑ i ∈ range n, v i
    · obtain ⟨s, hs, h1, h2⟩ := ih' t h
      exact ⟨s, hs.trans (range_subset_range.mpr (by omega)), h1, h2⟩
    · have hv := hc n (by omega)
      obtain ⟨s, hs, h1, h2⟩ := ih' (t - v n) (by omega)
      have hn : n ∉ s := fun m => by simpa using hs m
      refine ⟨insert n s, ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · simp
        · have := mem_range.mp (hs hx); exact mem_range.mpr (by omega)
      · rw [sum_insert hn]; omega
      · rw [sum_insert hn]; omega

/-- Ratios at most two give the completeness condition, with the first term as the gap. -/
theorem complete_of_ratio {v : ℕ → ℕ} (n : ℕ) (hr : ∀ k, k + 1 < n → v (k + 1) ≤ 2 * v k) :
    ∀ k < n, v k ≤ v 0 + ∑ i ∈ range k, v i := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := hr k hk
    have h2 := ih (by omega)
    rw [sum_range_succ]; omega


section
variable {n : ℕ} {V : Fin n → Finset ℕ} {R : ℕ → ℕ → Prop}
  {G : Finset (Fin n) → Finset (Fin n → ℕ)} {E : Finset ℕ → Finset ℕ → Finset (ℕ × ℕ)}

theorem good_empty (mG : ∀ S f, f ∈ G S ↔ (∀ i ∈ S, f i ∈ V i) ∧ (∀ i, i ∉ S → f i = 0) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ R (f i) (f j)) : (G ∅).card = 1 := by
  rw [card_eq_one]
  refine ⟨fun _ => 0, ?_⟩
  ext f
  rw [mG, mem_singleton]
  constructor
  · rintro ⟨_, h, _⟩; funext i; exact h i (by simp)
  · rintro rfl; simp

/-- Fixing one chosen value costs at least the freedom of that band. -/
theorem card_fixed (mG : ∀ S f, f ∈ G S ↔ (∀ i ∈ S, f i ∈ V i) ∧ (∀ i, i ∉ S → f i = 0) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ R (f i) (f j)) (S : Finset (Fin n)) {i : Fin n} (hi : i ∈ S) (u : ℕ) :
    ((G S).filter fun f => f i = u).card ≤ (G (S.erase i)).card := by
  classical
  refine card_le_card_of_injOn (fun f => Function.update f i 0) ?_ ?_
  · intro f hf
    obtain ⟨h1, h2, h3⟩ := (mG _ _).mp (mem_filter.mp hf).1
    refine (mG _ _).mpr ⟨fun k hk => ?_, fun k hk => ?_, fun k hk l hl ne => ?_⟩
    · simp only [Function.update_of_ne (ne_of_mem_erase hk)]; exact h1 k (mem_of_mem_erase hk)
    · by_cases e : k = i
      · subst e; simp
      · simp only [Function.update_of_ne e]
        exact h2 k fun m => hk (mem_erase.mpr ⟨e, m⟩)
    · simp only [Function.update_of_ne (ne_of_mem_erase hk),
        Function.update_of_ne (ne_of_mem_erase hl)]
      exact h3 k (mem_of_mem_erase hk) l (mem_of_mem_erase hl) ne
  · intro f hf g hg e
    have hf' := (mem_filter.mp hf).2
    have hg' := (mem_filter.mp hg).2
    funext k
    by_cases ek : k = i
    · subst ek; rw [hf', hg']
    · have := congrFun e k
      simpa only [Function.update_of_ne ek] using this

theorem extend_count (mG : ∀ S f, f ∈ G S ↔ (∀ i ∈ S, f i ∈ V i) ∧ (∀ i, i ∉ S → f i = 0) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ R (f i) (f j))
    (mE : ∀ A B p, p ∈ E A B ↔ p ∈ A ×ˢ B ∧ R p.1 p.2) (hsymm : ∀ u v, R u v → R v u) (S : Finset (Fin n)) {j : Fin n} (hj : j ∉ S) :
    (G S).card * (V j).card ≤ (G (insert j S)).card +
      ∑ i ∈ S, (E (V i) (V j)).card * (G (S.erase i)).card := by
  classical
  let P := (G S) ×ˢ (V j)
  let ok : (Fin n → ℕ) × ℕ → Prop := fun p => ∀ i ∈ S, ¬ R (p.1 i) p.2
  have split : P.card = (P.filter ok).card + (P.filter fun p => ¬ ok p).card :=
    (card_filter_add_card_filter_not ok).symm
  have h1 : (P.filter ok).card ≤ (G (insert j S)).card := by
    refine card_le_card_of_injOn (fun p => Function.update p.1 j p.2) ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
      obtain ⟨hf, hv⟩ := mem_product.mp hp1
      obtain ⟨a1, a2, a3⟩ := (mG _ _).mp hf
      have nej {k} (hk : k ∈ S) : k ≠ j := fun e => hj (e ▸ hk)
      refine (mG _ _).mpr ⟨fun k hk => ?_, fun k hk => ?_, fun k hk l hl ne => ?_⟩
      · rcases mem_insert.mp hk with rfl | hk
        · simpa using hv
        · simp only [Function.update_of_ne (nej hk)]; exact a1 k hk
      · have hkj : k ≠ j := fun e => hk (e ▸ mem_insert_self _ _)
        simp only [Function.update_of_ne hkj]
        exact a2 k fun m => hk (mem_insert_of_mem m)
      · rcases mem_insert.mp hk with ek | hk' <;> rcases mem_insert.mp hl with el | hl'
        · exact absurd (ek.trans el.symm) ne
        · subst ek
          simp only [Function.update_self, Function.update_of_ne (nej hl')]
          exact fun r => hp2 l hl' (hsymm _ _ r)
        · subst el
          simp only [Function.update_self, Function.update_of_ne (nej hk')]
          exact hp2 k hk'
        · simp only [Function.update_of_ne (nej hk'), Function.update_of_ne (nej hl')]
          exact a3 k hk' l hl' ne
    · intro p hp q hq e
      have zp := ((mG _ _).mp (mem_product.mp (mem_filter.mp hp).1).1).2.1 j hj
      have zq := ((mG _ _).mp (mem_product.mp (mem_filter.mp hq).1).1).2.1 j hj
      refine Prod.ext ?_ ?_
      · funext k
        by_cases ek : k = j
        · subst ek; rw [zp, zq]
        · have := congrFun e k
          simpa only [Function.update_of_ne ek] using this
      · have := congrFun e j
        simpa using this
  have h2 : (P.filter fun p => ¬ ok p).card ≤
      ∑ i ∈ S, (E (V i) (V j)).card * (G (S.erase i)).card := by
    have sub : (P.filter fun p => ¬ ok p) ⊆ S.biUnion fun i =>
        (E (V i) (V j)).biUnion fun e =>
          ((G S).filter fun f => f i = e.1) ×ˢ {e.2} := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
      obtain ⟨hf, hv⟩ := mem_product.mp hp1
      simp only [ok, not_forall, not_not] at hp2
      obtain ⟨i, hi, r⟩ := hp2
      refine mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr ⟨(p.1 i, p.2), ?_, ?_⟩⟩
      · exact (mE _ _ _).mpr ⟨mem_product.mpr ⟨((mG _ _).mp hf).1 i hi, hv⟩, r⟩
      · exact mem_product.mpr ⟨mem_filter.mpr ⟨hf, rfl⟩, mem_singleton_self _⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun i hi => ?_))
    refine card_biUnion_le.trans ?_
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun e _ => ?_
    rw [card_product, card_singleton, mul_one]
    exact card_fixed mG S hi e.1
  have : P.card = (G S).card * (V j).card := card_product _ _
  omega

/-- Weighted local lemma for one choice from each band (Rosenfeld counting). -/
theorem transversal (mE : ∀ A B p, p ∈ E A B ↔ p ∈ A ×ˢ B ∧ R p.1 p.2) (hsymm : ∀ u v, R u v → R v u) (β : Fin n → ℚ) (hβ : ∀ i, 0 < β i)
    (h : ∀ j, β j + ∑ i ∈ univ.erase j, ((E (V i) (V j)).card : ℚ) / β i ≤ (V j).card) :
    ∃ f : Fin n → ℕ, (∀ i, f i ∈ V i) ∧ ∀ i j, i ≠ j → ¬ R (f i) (f j) := by
  classical
  obtain ⟨G, mG⟩ : ∃ G : Finset (Fin n) → Finset (Fin n → ℕ), ∀ S f, f ∈ G S ↔
      (∀ i ∈ S, f i ∈ V i) ∧ (∀ i, i ∉ S → f i = 0) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ R (f i) (f j) := by
    refine ⟨fun S => (Fintype.piFinset fun i => if i ∈ S then V i else {0}).filter
      fun f => ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ R (f i) (f j), fun S f => ?_⟩
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h, hc⟩
      refine ⟨fun i hi => ?_, fun i hi => ?_, hc⟩
      · have := h i; rwa [if_pos hi] at this
      · have := h i; rw [if_neg hi] at this; exact mem_singleton.mp this
    · rintro ⟨h1, h2, hc⟩
      refine ⟨fun i => ?_, hc⟩
      by_cases hi : i ∈ S
      · rw [if_pos hi]; exact h1 i hi
      · rw [if_neg hi]; exact mem_singleton.mpr (h2 i hi)
  have step : ∀ m : ℕ, ∀ S : Finset (Fin n), S.card = m → ∀ j, j ∉ S →
      β j * (G S).card ≤ ((G (insert j S)).card : ℚ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro S hS j hj
      have er : ∀ i ∈ S, ((G (S.erase i)).card : ℚ) ≤ (G S).card / β i := by
        intro i hi
        have := ih (S.erase i).card (by rw [← hS]; exact card_erase_lt_of_mem hi) _ rfl i
          (notMem_erase i S)
        rw [insert_erase hi] at this
        rw [le_div_iff₀ (hβ i)]; linarith
      have hc : ((G S).card : ℚ) * (V j).card ≤ (G (insert j S)).card +
          ∑ i ∈ S, ((E (V i) (V j)).card : ℚ) * (G (S.erase i)).card := by
        exact_mod_cast extend_count mG mE hsymm S hj
      have hs : ∑ i ∈ S, ((E (V i) (V j)).card : ℚ) * (G (S.erase i)).card ≤
          (G S).card * ∑ i ∈ univ.erase j, ((E (V i) (V j)).card : ℚ) / β i := by
        rw [mul_sum]
        refine (sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (er i hi) (Nat.cast_nonneg _)).trans ?_
        refine (sum_le_sum_of_subset_of_nonneg (t := univ.erase j)
          (fun i hi => mem_erase.mpr ⟨fun e => hj (e ▸ hi), mem_univ _⟩) fun i _ _ => ?_).trans
          (sum_le_sum fun i _ => le_of_eq (by ring))
        have := hβ i
        positivity
      have hm := mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg (α := ℚ) (G S).card)
      rw [mul_add] at hm
      linarith
  have pos : ∀ S : Finset (Fin n), 0 < ((G S).card : ℚ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [good_empty mG]; norm_num
    | insert j S hj ih => exact (mul_pos (hβ j) ih).trans_le (step _ S rfl j hj)
  obtain ⟨f, hf⟩ := card_pos.mp (Nat.cast_pos.mp (pos univ))
  obtain ⟨h1, _, h3⟩ := (mG _ _).mp hf
  exact ⟨f, fun i => h1 i (mem_univ _), fun i j ne => h3 i (mem_univ _) j (mem_univ _) ne⟩

/-- The usual form: total edge density at each band at most one quarter. -/
theorem transversal_quarter (mE : ∀ A B p, p ∈ E A B ↔ p ∈ A ×ˢ B ∧ R p.1 p.2) (hsymm : ∀ u v, R u v → R v u) (hV : ∀ i, (V i).Nonempty)
    (h : ∀ j, ∑ i ∈ univ.erase j,
      ((E (V i) (V j)).card : ℚ) / ((V i).card * (V j).card) ≤ 1 / 4) :
    ∃ f : Fin n → ℕ, (∀ i, f i ∈ V i) ∧ ∀ i j, i ≠ j → ¬ R (f i) (f j) := by
  have c (i) : (0 : ℚ) < (V i).card := by exact_mod_cast card_pos.mpr (hV i)
  refine transversal mE hsymm (fun i => (V i).card / 2) (fun i => half_pos (c i)) fun j => ?_
  have e : ∑ i ∈ univ.erase j, ((E (V i) (V j)).card : ℚ) / ((V i).card / 2) =
      2 * (V j).card * ∑ i ∈ univ.erase j,
        ((E (V i) (V j)).card : ℚ) / ((V i).card * (V j).card) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have := (c i).ne'; have := (c j).ne'
    field_simp
  rw [e]
  nlinarith [h j, c j]

end
set_option maxHeartbeats 1000000 in
theorem finish {cand : ℕ → Finset ℕ} {E : Finset ℕ → Finset ℕ → Finset (ℕ × ℕ)}
    {near : ℕ → ℕ → Prop} {Good : ℕ → Prop} {g : ℕ}
    (hG : ∀ k, ∀ v ∈ cand k, Good v ∧ 0 < v)
    (hlt : ∀ i k, i < k → ∀ u ∈ cand i, ∀ v ∈ cand k, u < v)
    (hratio : ∀ k, ∀ u ∈ cand k, ∀ v ∈ cand (k + 1), v ≤ 2 * u)
    (h0 : ∀ v ∈ cand 0, v ≤ g)
    (mE : ∀ A B p, p ∈ E A B ↔ p ∈ A ×ˢ B ∧ (p.1 ∣ p.2 ∨ p.2 ∣ p.1))
    (nsymm : ∀ i k, near i k → near k i) (blk : ℕ → Finset ℕ)
    (hblk : ∀ k, blk k = (cand k).filter fun v => ∃ i < k, ¬ near i k ∧ ∃ u ∈ cand i, u ∣ v)
    (hb : ∀ k, (cand k).Nonempty ∧ 2 * (blk k).card ≤ (cand k).card)
    (hnear : ∀ n, ∀ k < n, ∑ i ∈ ((range n).erase k).filter (fun i => near i k),
      ((E (cand i) (cand k)).card : ℚ) / ((cand i).card * (cand k).card) ≤ 1 / 16) (t : ℕ) :
    ∃ s : Finset ℕ, (∀ v ∈ s, Good v) ∧ (∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬u ∣ v) ∧
      (∑ v ∈ s, v) ≤ t ∧ t < (∑ v ∈ s, v) + g := by
  let n := t + 1
  let V : ℕ → Finset ℕ := fun k => cand k \ blk k
  have Vsub (k) : V k ⊆ cand k := sdiff_subset
  have bsub (k) : blk k ⊆ cand k := by rw [hblk]; exact filter_subset _ _
  have Vcard (k) : (cand k).card ≤ 2 * (V k).card := by
    have h1 : (V k).card = (cand k).card - (blk k).card := card_sdiff_of_subset (bsub k)
    have := (hb k).2
    omega
  have cpos (k) : 0 < (cand k).card := card_pos.mpr (hb k).1
  have Vne (k) : (V k).Nonempty := card_pos.mp (by have := Vcard k; have := cpos k; omega)
  have far0 : ∀ i k, i ≠ k → ¬ near i k → E (V i) (V k) = ∅ := by
    intro i k ne hf
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨u, v⟩ hp
    obtain ⟨hp1, hp2⟩ := (mE _ _ _).mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp hp1
    have hu' := Vsub i hu
    have hv' := Vsub k hv
    have pu : 0 < u := (hG _ _ hu').2
    have pv : 0 < v := (hG _ _ hv').2
    rcases lt_or_gt_of_ne ne with lt | lt
    · have huv := hlt _ _ lt _ hu' _ hv'
      rcases hp2 with d | d
      · exact (mem_sdiff.mp hv).2 (by rw [hblk]; exact mem_filter.mpr ⟨hv', i, lt, hf, u, hu', d⟩)
      · exact absurd (Nat.le_of_dvd pu d) (by simp only at huv ⊢; omega)
    · have huv := hlt _ _ lt _ hv' _ hu'
      rcases hp2 with d | d
      · exact absurd (Nat.le_of_dvd pv d) (by simp only at huv ⊢; omega)
      · exact (mem_sdiff.mp hu).2
          (by rw [hblk]; exact mem_filter.mpr ⟨hu', k, lt, fun h => hf (nsymm _ _ h), v, hv', d⟩)
  have key : ∀ k < n, ∑ i ∈ (range n).erase k,
      ((E (V i) (V k)).card : ℚ) / ((V i).card * (V k).card) ≤ 1 / 4 := by
    intro k hk
    have h16 := hnear n k hk
    rw [← sum_filter_add_sum_filter_not ((range n).erase k) (fun i => near i k)]
    have z : ∑ i ∈ ((range n).erase k).filter (fun i => ¬ near i k),
        ((E (V i) (V k)).card : ℚ) / ((V i).card * (V k).card) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      obtain ⟨h1, h2⟩ := mem_filter.mp hi
      rw [far0 i k (ne_of_mem_erase h1) h2]; simp
    rw [z, add_zero]
    calc _ ≤ ∑ i ∈ ((range n).erase k).filter (fun i => near i k),
          4 * (((E (cand i) (cand k)).card : ℚ) / ((cand i).card * (cand k).card)) := by
          refine sum_le_sum fun i _ => ?_
          have e1 : ((E (V i) (V k)).card : ℚ) ≤ (E (cand i) (cand k)).card := by
            exact_mod_cast card_le_card (by
              intro p hp
              obtain ⟨x, y⟩ := (mE _ _ _).mp hp
              exact (mE _ _ _).mpr ⟨product_subset_product (Vsub i) (Vsub k) x, y⟩)
          have a1 : ((cand i).card : ℚ) ≤ 2 * (V i).card := by exact_mod_cast Vcard i
          have a2 : ((cand k).card : ℚ) ≤ 2 * (V k).card := by exact_mod_cast Vcard k
          have c1 : (0 : ℚ) < (cand i).card := by exact_mod_cast cpos i
          have c2 : (0 : ℚ) < (cand k).card := by exact_mod_cast cpos k
          have d1 : (0 : ℚ) < (V i).card := by linarith
          have d2 : (0 : ℚ) < (V k).card := by linarith
          rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos d1 d2) (mul_pos c1 c2)]
          have b : ((cand i).card : ℚ) * (cand k).card ≤ 4 * ((V i).card * (V k).card) := by
            nlinarith
          have e0 : (0 : ℚ) ≤ (E (V i) (V k)).card := Nat.cast_nonneg _
          calc ((E (V i) (V k)).card : ℚ) * ((cand i).card * (cand k).card)
              ≤ (E (V i) (V k)).card * (4 * ((V i).card * (V k).card)) :=
                mul_le_mul_of_nonneg_left b e0
            _ ≤ (E (cand i) (cand k)).card * (4 * ((V i).card * (V k).card)) :=
                mul_le_mul_of_nonneg_right e1 (by positivity)
            _ = _ := by ring
      _ ≤ 1 / 4 := by rw [← mul_sum]; linarith
  have fin : ∀ j : Fin n, ∑ i ∈ univ.erase j,
      ((E (V i) (V j)).card : ℚ) / ((V i).card * (V j).card) ≤ 1 / 4 := by
    intro j
    refine le_trans (le_of_eq ?_) (key j j.2)
    refine sum_bij (fun (i : Fin n) _ => (i : ℕ)) ?_ ?_ ?_ ?_
    · intro i hi
      exact mem_erase.mpr ⟨fun e => ne_of_mem_erase hi (Fin.ext e), mem_range.mpr i.2⟩
    · intro a _ b _ e; exact Fin.ext e
    · intro b hb'
      refine ⟨⟨b, mem_range.mp (mem_of_mem_erase hb')⟩, mem_erase.mpr ⟨?_, mem_univ _⟩, rfl⟩
      intro e; exact ne_of_mem_erase hb' (congrArg Fin.val e)
    · intro i _; rfl
  obtain ⟨f, hf, hc⟩ := transversal_quarter (V := fun i : Fin n => V i) (R := fun u v => u ∣ v ∨ v ∣ u)
    mE (fun u v h => h.symm) (fun i => Vne i) fin
  let v : ℕ → ℕ := fun i => if h : i < n then f ⟨i, h⟩ else 0
  have hv (i) (h : i < n) : v i = f ⟨i, h⟩ := dif_pos h
  have vc (i) (h : i < n) : v i ∈ cand i := by rw [hv i h]; exact Vsub i (hf ⟨i, h⟩)
  have hr : ∀ k, k + 1 < n → v (k + 1) ≤ 2 * v k := fun k hk =>
    hratio k _ (vc k (by omega)) _ (vc (k + 1) hk)
  have ha : ∀ i < n, ∀ j < n, i ≠ j → ¬ v i ∣ v j := by
    intro i hi j hj ne d
    rw [hv i hi, hv j hj] at d
    exact hc ⟨i, hi⟩ ⟨j, hj⟩ (fun e => ne (congrArg Fin.val e)) (Or.inl d)
  have htop : t < v 0 + ∑ i ∈ range n, v i := by
    have : ∑ i ∈ range n, 1 ≤ ∑ i ∈ range n, v i :=
      sum_le_sum fun i hi => (hG _ _ (vc i (mem_range.mp hi))).2
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨s, hs', h1, h2⟩ := net n (complete_of_ratio n hr) t htop
  have lt {i} (hi : i ∈ s) : i < n := mem_range.mp (hs' hi)
  have inj : Set.InjOn v (s : Set ℕ) := by
    intro i hi j hj e
    by_contra ne
    exact ha i (lt hi) j (lt hj) ne (e ▸ dvd_refl _)
  have tot : ∑ x ∈ s.image v, x = ∑ i ∈ s, v i := sum_image inj
  refine ⟨s.image v, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (hG _ _ (vc i (lt hi))).1
  · intro x hx y hy ne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact ha i (lt hi) j (lt hj) fun e => ne (by rw [e])
  · rw [tot]; exact h1
  · rw [tot]; have := h0 _ (vc 0 (by omega)); omega

/-- The safe weights: indices 35m+19, coprime to 35 by Ramanujan's congruences. -/
noncomputable def u (m : ℕ) : ℕ := OMA.S_oeis_a000041.a (35 * m + 19) + 2

/-- Block boundaries. A block at `s` has `sqrt s / 50 + 1` consecutive values of `m`. -/
def st : ℕ → ℕ
  | 0 => 234
  | j + 1 => st j + (Nat.sqrt (st j) / 50 + 1)

noncomputable def band (j : ℕ) : Finset ℕ := (Ico (st j) (st (j + 1))).image u

theorem u_lt {i j : ℕ} (h : i < j) : u i < u j := by
  have := A000041.Rama.a_strictMono (i := 35 * i + 19) (j := 35 * j + 19) (by omega) (by omega)
  unfold u; omega

theorem u_le {i j : ℕ} (h : i ≤ j) : u i ≤ u j := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (u_lt h).le

theorem st_succ (j : ℕ) : st (j + 1) = st j + (Nat.sqrt (st j) / 50 + 1) := rfl

theorem st_ge (j : ℕ) : 234 ≤ st j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [st_succ]; omega

theorem st_mono {i j : ℕ} (h : i ≤ j) : st i ≤ st j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [st_succ]; omega

theorem mem_band {j v : ℕ} : v ∈ band j ↔ ∃ m, st j ≤ m ∧ m < st (j + 1) ∧ u m = v := by
  unfold band
  simp only [mem_image, mem_Ico, and_assoc]

/-- Supply: every block holds a weight. This is now a theorem. -/
theorem band_nonempty (j : ℕ) : (band j).Nonempty :=
  ⟨u (st j), mem_band.mpr ⟨st j, le_rfl, by rw [st_succ]; omega, rfl⟩⟩

theorem band_lt (i k : ℕ) (h : i < k) : ∀ x ∈ band i, ∀ y ∈ band k, x < y := by
  intro x hx y hy
  obtain ⟨m, _, hm, rfl⟩ := mem_band.mp hx
  obtain ⟨m', hm', _, rfl⟩ := mem_band.mp hy
  have := st_mono (i := i + 1) (j := k) h
  exact u_lt (by omega)

/-- The span of two consecutive blocks fits in the range of the ratio bound on main. -/
theorem span (s m m' : ℕ) (hs : 234 ≤ s) (h1 : s ≤ m)
    (h2 : m' < s + (Nat.sqrt s / 50 + 1) +
      (Nat.sqrt (s + (Nat.sqrt s / 50 + 1)) / 50 + 1)) (h3 : m ≤ m') :
    35 * m' + 19 ≤ 35 * m + 19 + Nat.sqrt (35 * m + 19) / 2 := by
  obtain ⟨r, hr⟩ : ∃ r, r = Nat.sqrt s := ⟨_, rfl⟩
  have r1 : r * r ≤ s := hr ▸ Nat.sqrt_le s
  have r2 : s < (r + 1) * (r + 1) := hr ▸ Nat.lt_succ_sqrt s
  rw [← hr] at h2
  have r3 : Nat.sqrt (s + (r / 50 + 1)) < r + 2 := by
    rw [Nat.sqrt_lt]
    have : r / 50 ≤ r := Nat.div_le_self r 50
    nlinarith
  have r4 : 70 * (m' - m) ≤ Nat.sqrt (35 * m + 19) := by
    rw [Nat.le_sqrt]
    have hd : m' - m ≤ r / 50 + (r + 1) / 50 + 1 := by omega
    by_cases small : r < 49
    · have : m' - m ≤ 1 := by omega
      nlinarith
    · have : 50 * (m' - m) ≤ 2 * r + 51 := by omega
      have e : 70 * (m' - m) ≤ 5 * r := by omega
      nlinarith
  omega

theorem band_ratio (ratio : OMA.R_oeis_a000041_R1_H2_R1.H2) (k : ℕ) :
    ∀ x ∈ band k, ∀ y ∈ band (k + 1), y ≤ 2 * x := by
  intro x hx y hy
  obtain ⟨m, hm, hm2, rfl⟩ := mem_band.mp hx
  obtain ⟨m', hm', hm2', rfl⟩ := mem_band.mp hy
  have g := st_ge k
  rw [st_succ (k + 1), st_succ k] at hm2'
  have hle : m ≤ m' := by omega
  exact ratio (35 * m + 19) (35 * m' + 19) (by omega) (by omega)
    (span (st k) m m' g hm hm2' hle)

theorem u_def (m : ℕ) : u m = OMA.S_oeis_a000041.a (35 * m + 19) + 2 := by unfold u; rfl

theorem u_of (m i t : ℕ) (hi : 35 * m + 19 = i) (h : OMA.S_oeis_a000041.a i + 2 = t) :
    u m = t := by rw [u_def, hi, h]

theorem u_top : u 234 = A000041.Core.top :=
  u_of 234 8209 A000041.Core.top (by norm_num) A000041.Core.values_facts.2

theorem ar1 (t s g : ℕ) (h : t < s + g) : t - s ≤ g := by omega
theorem ar2 (l t s n : ℕ) (h : l + t = n) (h2 : s ≤ t) : l + (t - s) + s = n := by omega

theorem pack {n : ℕ} (c : Finset ℕ)
    (hw : ∀ v ∈ c, ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2)
    (hac : ∀ x ∈ c, ∀ y ∈ c, x ≠ y → ¬ x ∣ y) (hs : ∑ v ∈ c, v = n) :
    ∃ (j : ℕ) (b : Fin j → ℕ), (∀ i, ∃ k : ℕ, 0 < k ∧ b i = OMA.S_oeis_a000041.a k + 2) ∧
      (∀ i i', i ≠ i' → ¬ b i ∣ b i') ∧ ∑ i, b i = n := by
  let e := c.equivFin.symm
  refine ⟨c.card, fun i => (e i).val, fun i => hw _ (e i).property, ?_, ?_⟩
  · intro i j hij
    exact hac _ (e i).property _ (e j).property fun h => hij (e.injective (Subtype.ext h))
  · calc
      ∑ i, (e i).val = ∑ j : ↥c, j.val := Fintype.sum_equiv e _ _ fun _ => rfl
      _ = ∑ v ∈ c, v := Finset.sum_coe_sort _ id
      _ = n := hs


theorem H2_of_near {near : ℕ → ℕ → Prop} (nsymm : ∀ i k, near i k → near k i) (fin : OMA.R_oeis_a000041_R1_H2_R2.H1) (ratio : OMA.R_oeis_a000041_R1_H2_R1.H2) 
    (far : ∀ k, 2 * ((band k).filter fun v => ∃ i < k, ¬ near i k ∧ ∃ x ∈ band i, x ∣ v).card ≤
      (band k).card)
    (dens : ∀ n, ∀ k < n, ∑ i ∈ ((range n).erase k).filter (fun i => near i k),
      (((band i ×ˢ band k).filter fun p => p.1 ∣ p.2 ∨ p.2 ∣ p.1).card : ℚ) /
        ((band i).card * (band k).card) ≤ 1 / 16) :
    OMA.R_oeis_a000041_R1.H2 := by
  intro n hn
  have utop := u_top
  by_cases low : n ≤ 2 * 2^128 + 60
  · obtain ⟨s, hs, ha, he⟩ := fin n (by omega) low
    exact pack s (fun v hv => (hs v hv).2) ha he
  obtain ⟨t, ht⟩ : ∃ t, A000041.CoreP.LO + t = n :=
    ⟨n - A000041.CoreP.LO, Nat.add_sub_cancel' (A000041.CoreP.LO_le.trans (by omega))⟩
  obtain ⟨s, hs, ha, hlo, hhi⟩ := finish (cand := band)
    (E := fun A B => (A ×ˢ B).filter fun p => p.1 ∣ p.2 ∨ p.2 ∣ p.1)
    (near := near)
    (Good := fun v => ∃ m, 234 ≤ m ∧ v = u m) (g := u 234)
    (by
      intro k v hv
      obtain ⟨m, hm, _, rfl⟩ := mem_band.mp hv
      exact ⟨⟨m, (st_ge k).trans hm, rfl⟩, by unfold u; omega⟩)
    band_lt (band_ratio ratio)
    (by
      intro v hv
      obtain ⟨m, hm, hm2, rfl⟩ := mem_band.mp hv
      have e0 : st 0 = 234 := rfl
      have e1 : st 1 = 235 := by
        have : Nat.sqrt 234 = 15 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
        rw [st_succ, e0, this]
      rw [e0] at hm; rw [zero_add, e1] at hm2
      have : m = 234 := by omega
      rw [this])
    (fun A B p => mem_filter)
    nsymm
    (fun k => (band k).filter fun v => ∃ i < k, ¬ near i k ∧
      ∃ x ∈ band i, x ∣ v)
    (fun k => by ext v; simp only [mem_filter])
    (by
      intro k
      exact ⟨band_nonempty k, by convert far k⟩)
    (fun n k hk => by convert dens n k hk) t
  obtain ⟨c, hcZ, hsum⟩ := A000041.CoreP.Z_cover (t - ∑ v ∈ s, v)
    (by rw [← utop]; exact ar1 _ _ _ hhi)
  have sep (x) (hx : x ∈ c) (y) (hy : y ∈ s) : x < y := by
    obtain ⟨m, hm, rfl⟩ := hs y hy
    have := A000041.CoreP.Z_lt x (hcZ hx)
    rw [← utop] at this
    exact this.trans_le (u_le hm)
  have dis : Disjoint c s := disjoint_left.mpr fun x hx hy => lt_irrefl x (sep x hx x hy)
  have hw : ∀ v ∈ c ∪ s, ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2 := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact A000041.CoreP.Z_weight v (hcZ h)
    · obtain ⟨m, _, rfl⟩ := hs v h
      exact ⟨35 * m + 19, by omega, rfl⟩
  have hac : ∀ x ∈ c ∪ s, ∀ y ∈ c ∪ s, x ≠ y → ¬ x ∣ y := by
    intro x hx y hy ne
    rcases mem_union.mp hx with h | h <;> rcases mem_union.mp hy with g | g
    · exact A000041.CoreP.Z_anti x (hcZ h) y (hcZ g) ne
    · intro div
      obtain ⟨m, _, rfl⟩ := hs y g
      have one : Nat.gcd x 35 = 1 := Nat.Coprime.of_dvd_left div (A000041.Rama.coprime_35 m)
      have := A000041.CoreP.Z_gcd x (hcZ h)
      omega
    · intro div
      obtain ⟨_, _, e⟩ := hw y hy
      exact (Nat.not_le_of_lt (sep y g x h)) (Nat.le_of_dvd (by rw [e]; exact Nat.succ_pos _) div)
    · exact ha _ h _ g ne
  exact pack (c ∪ s) hw hac (by rw [sum_union dis, hsum]; exact ar2 _ _ _ _ ht hlo)

theorem st_single : ∀ j ≤ 2266, st j = 234 + j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [st_succ, ih (by omega)]
    have : Nat.sqrt (234 + j) < 50 := by rw [Nat.sqrt_lt]; omega
    rw [Nat.div_eq_of_lt this]
    omega

theorem u_value {k : ℕ} (hk : k < A000041.Fin1.values.length) :
    u (234 + k) = A000041.Fin1.values[k] :=
  (u_def (234 + k)).trans (A000041.Fin1.value_eq k hk)

theorem mem_single {k v : ℕ} (hk : k < 2266) : v ∈ band k ↔ v = u (234 + k) := by
  rw [mem_band, st_single k (by omega), st_single (k + 1) (by omega)]
  constructor
  · rintro ⟨m, h1, h2, rfl⟩
    rw [show m = 234 + k by omega]
  · rintro rfl
    exact ⟨234 + k, by omega, by omega, rfl⟩

theorem no_div {i k : ℕ} (hk : k < 2266) (hik : i < k) : ¬ u (234 + i) ∣ u (234 + k) := by
  have hl : k < A000041.Fin1.values.length := by rw [A000041.Fin1.len]; exact hk
  rw [u_value hl, u_value (hik.trans hl)]
  exact A000041.Fin2.pairs hl hik


/-! ## Near blocks: no division at all -/

theorem u_mod (m : ℕ) : u m % 35 = 2 := by
  have h5 := A000041.Rama.mod_five (7 * m + 3)
  have h7 := A000041.Rama.mod_seven (5 * m + 2)
  rw [show 5 * (7 * m + 3) + 4 = 35 * m + 19 by ring] at h5
  rw [show 7 * (5 * m + 2) + 5 = 35 * m + 19 by ring] at h7
  rw [u_def]
  generalize OMA.S_oeis_a000041.a (35 * m + 19) = x at *
  omega

/-- A quotient of two upper weights is 1 mod 35. -/
theorem quotient_mod {m m' f : ℕ} (h : u m' = u m * f) : f % 35 = 1 := by
  have h1 := u_mod m
  have h2 := u_mod m'
  rw [h, Nat.mul_mod, h1] at h2
  have : f % 35 < 35 := Nat.mod_lt _ (by norm_num)
  omega

/-- Different upper weights with ratio below 36 never divide each other. -/
theorem no_small_quotient {m m' : ℕ} (hlt : u m < u m') (hr : u m' < 36 * u m) : ¬ u m ∣ u m' := by
  rintro ⟨f, hf⟩
  have h1 := quotient_mod hf
  have h2 : f < 36 := by
    by_contra hc
    have : u m * 36 ≤ u m * f := Nat.mul_le_mul_left _ (by omega)
    rw [hf] at hr; linarith
  have h3 : f ≠ 1 := by rintro rfl; rw [mul_one] at hf; omega
  omega

/-- One use of the ratio bound moves `m` by at most `reach m`. -/
def reach (m : ℕ) : ℕ := Nat.sqrt (35 * m + 19) / 70

theorem reach_mono {m m' : ℕ} (h : m ≤ m') : reach m ≤ reach m' :=
  Nat.div_le_div_right (Nat.sqrt_le_sqrt (by omega))

theorem ratio_steps (ratio : OMA.R_oeis_a000041_R1_H2_R1.H2) {m : ℕ} (hm : 234 ≤ m) (r : ℕ) :
    u (m + r * reach m) ≤ 2 ^ r * u m := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hle : m ≤ m + r * reach m := by omega
    have hmono := reach_mono hle
    have h := ratio (35 * (m + r * reach m) + 19) (35 * (m + r * reach m + reach m) + 19)
      (by omega) (by omega) (by
        have : 70 * reach (m + r * reach m) ≤ Nat.sqrt (35 * (m + r * reach m) + 19) := by
          unfold reach; exact Nat.mul_div_le _ _
        generalize Nat.sqrt (35 * (m + r * reach m) + 19) = q at *
        generalize r * reach m = t at *
        omega)
    rw [← u_def, ← u_def] at h
    rw [show m + (r + 1) * reach m = m + r * reach m + reach m by ring, pow_succ]
    linarith

/-- Blocks are near if five uses of the ratio bound reach from one to the end of the other. -/
def Near (i k : ℕ) : Prop := st (max i k + 1) ≤ st (min i k) + 5 * reach (st (min i k)) + 1

theorem near_symm (i k : ℕ) (h : Near i k) : Near k i := by
  unfold Near at *; rwa [max_comm, min_comm]

theorem near_no_div (ratio : OMA.R_oeis_a000041_R1_H2_R1.H2) {i k : ℕ} (hik : i < k)
    (h : Near i k) : ∀ x ∈ band i, ∀ y ∈ band k, ¬ x ∣ y := by
  intro x hx y hy
  have hxy := band_lt i k hik x hx y hy
  obtain ⟨m, hm, _, rfl⟩ := mem_band.mp hx
  obtain ⟨m', _, hm', rfl⟩ := mem_band.mp hy
  unfold Near at h
  rw [max_eq_right hik.le, min_eq_left hik.le] at h
  have h234 : 234 ≤ m := (st_ge i).trans hm
  have hr := reach_mono hm
  have hb : u m' ≤ u (m + 5 * reach m) := u_le (by omega)
  have h32 := ratio_steps ratio h234 5
  have pos : 0 < u m := by rw [u_def]; exact Nat.succ_pos _
  exact no_small_quotient hxy (by
    have : u m' ≤ 2 ^ 5 * u m := hb.trans h32
    norm_num at this
    linarith)

theorem near_density (ratio : OMA.R_oeis_a000041_R1_H2_R1.H2) (n k : ℕ) :
    ∑ i ∈ ((range n).erase k).filter (fun i => Near i k),
      (((band i ×ˢ band k).filter fun p => p.1 ∣ p.2 ∨ p.2 ∣ p.1).card : ℚ) /
        ((band i).card * (band k).card) ≤ 1 / 16 := by
  have hz : ∑ i ∈ ((range n).erase k).filter (fun i => Near i k),
      (((band i ×ˢ band k).filter fun p => p.1 ∣ p.2 ∨ p.2 ∣ p.1).card : ℚ) /
        ((band i).card * (band k).card) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨h1, hn⟩ := mem_filter.mp hi
    have ne : i ≠ k := ne_of_mem_erase h1
    have pos : ∀ j, ∀ w ∈ band j, 0 < w := by
      intro j w hw
      obtain ⟨m, _, _, rfl⟩ := mem_band.mp hw
      rw [u_def]; exact Nat.succ_pos _
    have : ((band i ×ˢ band k).filter fun p => p.1 ∣ p.2 ∨ p.2 ∣ p.1) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro ⟨x, y⟩ hp
      obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
      obtain ⟨hx, hy⟩ := mem_product.mp hp1
      simp only at hx hy hp2
      rcases lt_or_gt_of_ne ne with lt | lt
      · rcases hp2 with d | d
        · exact near_no_div ratio lt hn x hx y hy d
        · exact absurd (Nat.le_of_dvd (pos i x hx) d) (not_le.mpr (band_lt i k lt x hx y hy))
      · rcases hp2 with d | d
        · exact absurd (Nat.le_of_dvd (pos k y hy) d) (not_le.mpr (band_lt k i lt y hy x hx))
        · exact near_no_div ratio lt (near_symm _ _ hn) y hy x hx d
    rw [this]; simp
  rw [hz]; norm_num


/-- The one condition that is left: from block 2266 on, divisors in lower blocks that are not near
block at most half of a block. -/
def Far : Prop := ∀ k, 2266 ≤ k →
  2 * ((band k).filter fun v => ∃ i < k, ¬ Near i k ∧ ∃ x ∈ band i, x ∣ v).card ≤ (band k).card

theorem H2_of_far (fin : OMA.R_oeis_a000041_R1_H2_R2.H1)
    (ratio : OMA.R_oeis_a000041_R1_H2_R1.H2) (h : Far) : OMA.R_oeis_a000041_R1.H2 := by
  refine H2_of_near near_symm fin ratio (fun k => ?_) (fun n k _ => near_density ratio n k)
  by_cases hk : 2266 ≤ k
  · exact h k hk
  · have hk' : k < 2266 := by omega
    have : ((band k).filter fun v => ∃ i < k, ¬ Near i k ∧ ∃ x ∈ band i, x ∣ v) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨h1, i, hi, _, x, hx, d⟩ := mem_filter.mp hv
      rw [mem_single hk'] at h1
      rw [mem_single (hi.trans hk')] at hx
      rw [h1, hx] at d
      exact no_div hk' hi d
    rw [this]; simp

end A000041.E39
#print axioms A000041.E39.near_density
#print axioms A000041.E39.H2_of_far
