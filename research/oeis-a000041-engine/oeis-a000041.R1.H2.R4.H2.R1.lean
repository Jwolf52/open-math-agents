import OMAReductions.R_oeis_a000041_R1_H2_R4

/-!
# Upper weights in bands: supply, far divisors, near divisors
One weight is chosen from each band, with no dividing pair. Subset sums of such a sequence leave
gaps below the core width of R4. The choice exists by a weighted local lemma (Rosenfeld counting).
Band k holds the admissible weights from 2^144*(3/2)^k to 4/3 of that. Bands i and k are near if
the square of their distance is at most the larger index. Credit for R4: Koutawars. The local-lemma
use and the near-range estimate are in board notes of conwaypc98-netizen.
-/
namespace OMA.R_oeis_a000041_R1_H2_R4_H2_R1
open Finset Classical

/-- Supply: no band is empty. -/
def H1 : Prop := ∀ k : ℕ, ∃ v : ℕ, (∃ m : ℕ, 0 < m ∧ v = OMA.S_oeis_a000041.a m + 2) ∧
  2^144 ≤ v ∧ v.Coprime 3380195 ∧ 2^144 * 3^k ≤ v * 2^k ∧ 3 * v * 2^k ≤ 4 * (2^144 * 3^k)

/-- Far divisors: they block at most half of each band. -/
def H2 : Prop :=
  let C := fun k : ℕ => (range (2^145 * 3^k + 1)).filter fun v : ℕ =>
    (∃ m : ℕ, 0 < m ∧ v = OMA.S_oeis_a000041.a m + 2) ∧ 2^144 ≤ v ∧ v.Coprime 3380195 ∧
    2^144 * 3^k ≤ v * 2^k ∧ 3 * v * 2^k ≤ 4 * (2^144 * 3^k)
  ∀ k : ℕ, 2 * ((C k).filter fun v => ∃ i < k, k < (k - i)^2 ∧ ∃ u ∈ C i, u ∣ v).card ≤ (C k).card

/-- Near divisors: the total edge density at each band is at most 1/16. -/
def H3 : Prop :=
  let C := fun k : ℕ => (range (2^145 * 3^k + 1)).filter fun v : ℕ =>
    (∃ m : ℕ, 0 < m ∧ v = OMA.S_oeis_a000041.a m + 2) ∧ 2^144 ≤ v ∧ v.Coprime 3380195 ∧
    2^144 * 3^k ≤ v * 2^k ∧ 3 * v * 2^k ≤ 4 * (2^144 * 3^k)
  ∀ n : ℕ, ∀ k < n, ∑ i ∈ ((range n).erase k).filter
      (fun i => (max i k - min i k)^2 ≤ max i k),
    (((C i ×ˢ C k).filter fun p => p.1 ∣ p.2 ∨ p.2 ∣ p.1).card : ℚ) /
      ((C i).card * (C k).card) ≤ 1 / 16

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
theorem ratio_cand {cand : ℕ → Finset ℕ} (mC : ∀ k v, v ∈ cand k → ((∃ m : ℕ, 0 < m ∧ v = OMA.S_oeis_a000041.a m + 2) ∧ 2^144 ≤ v ∧
      v.Coprime 3380195) ∧ 2^144 * 3^k ≤ v * 2^k ∧ 3 * v * 2^k ≤ 4 * (2^144 * 3^k)) {k u v : ℕ} (hu : u ∈ cand k) (hv : v ∈ cand (k + 1)) : v ≤ 2 * u := by
  have h1 := (mC _ _ hu).2.1
  have h2 := (mC _ _ hv).2.2
  rw [pow_succ 3 k, pow_succ 2 k] at h2
  have hp : 0 < 2^k := by positivity
  refine Nat.le_of_mul_le_mul_right (c := 2^k) ?_ hp
  generalize 2^144 = C at *
  generalize 3^k = A at *
  generalize 2^k = B at *
  nlinarith

theorem lt_cand_succ {cand : ℕ → Finset ℕ} (mC : ∀ k v, v ∈ cand k → ((∃ m : ℕ, 0 < m ∧ v = OMA.S_oeis_a000041.a m + 2) ∧ 2^144 ≤ v ∧
      v.Coprime 3380195) ∧ 2^144 * 3^k ≤ v * 2^k ∧ 3 * v * 2^k ≤ 4 * (2^144 * 3^k)) {k u v : ℕ} (hu : u ∈ cand k) (hv : 2^144 * 3^(k+1) ≤ v * 2^(k+1)) : u < v := by
  have h1 := (mC _ _ hu).2.2
  rw [pow_succ 3 k, pow_succ 2 k] at hv
  have hp : 0 < 2^k := by positivity
  have hq : 0 < 2^144 * 3^k := by positivity
  refine Nat.lt_of_mul_lt_mul_right (a := 2^k) ?_
  generalize 2^144 = C at *
  generalize 3^k = A at *
  generalize 2^k = B at *
  nlinarith

theorem lo_mono {v i : ℕ} {k : ℕ} (hik : i ≤ k) (hv : 2^144 * 3^k ≤ v * 2^k) :
    2^144 * 3^i ≤ v * 2^i := by
  induction k, hik using Nat.le_induction with
  | base => exact hv
  | succ k _ ih =>
    apply ih
    clear ih
    rw [pow_succ 3 k, pow_succ 2 k] at hv
    generalize 2^144 = C at *
    generalize 3^k = A at *
    generalize 2^k = B at *
    nlinarith [Nat.zero_le (C * A)]

theorem lt_cand {cand : ℕ → Finset ℕ} (mC : ∀ k v, v ∈ cand k → ((∃ m : ℕ, 0 < m ∧ v = OMA.S_oeis_a000041.a m + 2) ∧ 2^144 ≤ v ∧
      v.Coprime 3380195) ∧ 2^144 * 3^k ≤ v * 2^k ∧ 3 * v * 2^k ≤ 4 * (2^144 * 3^k)) {i k u v : ℕ} (hik : i < k) (hu : u ∈ cand i) (hv : v ∈ cand k) : u < v :=
  lt_cand_succ mC hu (lo_mono hik (mC _ _ hv).2.1)

set_option maxHeartbeats 1000000 in
theorem finish {cand : ℕ → Finset ℕ} {E : Finset ℕ → Finset ℕ → Finset (ℕ × ℕ)} {near : ℕ → ℕ → Prop}
    (mC : ∀ k v, v ∈ cand k → ((∃ m : ℕ, 0 < m ∧ v = OMA.S_oeis_a000041.a m + 2) ∧ 2^144 ≤ v ∧
      v.Coprime 3380195) ∧ 2^144 * 3^k ≤ v * 2^k ∧ 3 * v * 2^k ≤ 4 * (2^144 * 3^k))
    (mE : ∀ A B p, p ∈ E A B ↔ p ∈ A ×ˢ B ∧ (p.1 ∣ p.2 ∨ p.2 ∣ p.1))
    (nsymm : ∀ i k, near i k → near k i) (blk : ℕ → Finset ℕ)
    (hblk : ∀ k, blk k = (cand k).filter fun v => ∃ i < k, ¬ near i k ∧ ∃ u ∈ cand i, u ∣ v)
    (hb : ∀ k, (cand k).Nonempty ∧ 2 * (blk k).card ≤ (cand k).card)
    (hnear : ∀ n, ∀ k < n, ∑ i ∈ ((range n).erase k).filter (fun i => near i k),
      ((E (cand i) (cand k)).card : ℚ) / ((cand i).card * (cand k).card) ≤ 1 / 16) (t : ℕ) :
    ∃ s : Finset ℕ,
      (∀ v ∈ s, (∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2) ∧ 2^144 ≤ v ∧ v.Coprime 3380195) ∧
      (∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬u ∣ v) ∧ (∑ v ∈ s,v) ≤ t ∧
      t ≤ (∑ v ∈ s,v) + 190717392636042330397782584795588923476632677 := by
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
    have pu : 0 < u := lt_of_lt_of_le (by positivity) (mC _ _ hu').1.2.1
    have pv : 0 < v := lt_of_lt_of_le (by positivity) (mC _ _ hv').1.2.1
    rcases lt_or_gt_of_ne ne with lt | lt
    · have huv := lt_cand mC lt hu' hv'
      rcases hp2 with d | d
      · exact (mem_sdiff.mp hv).2 (by rw [hblk]; exact mem_filter.mpr ⟨hv', i, lt, hf, u, hu', d⟩)
      · exact absurd (Nat.le_of_dvd pu d) (by simp only at huv ⊢; omega)
    · have huv := lt_cand mC lt hv' hu'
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
    ratio_cand mC (vc k (by omega)) (vc (k + 1) hk)
  have ha : ∀ i < n, ∀ j < n, i ≠ j → ¬ v i ∣ v j := by
    intro i hi j hj ne d
    rw [hv i hi, hv j hj] at d
    exact hc ⟨i, hi⟩ ⟨j, hj⟩ (fun e => ne (congrArg Fin.val e)) (Or.inl d)
  have h0 : v 0 ≤ 190717392636042330397782584795588923476632677 + 1 := by
    have := (mC _ _ (vc 0 (by omega))).2.2
    simp only [pow_zero, mul_one] at this
    omega
  have htop : t < v 0 + ∑ i ∈ range n, v i := by
    have : ∑ i ∈ range n, 1 ≤ ∑ i ∈ range n, v i := by
      refine sum_le_sum fun i hi => ?_
      have := (mC _ _ (vc i (mem_range.mp hi))).1.2.1
      exact le_trans (by norm_num) this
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
    exact (mC _ _ (vc i (lt hi))).1
  · intro x hx y hy ne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact ha i (lt hi) j (lt hj) fun e => ne (by rw [e])
  · rw [tot]; exact h1
  · rw [tot]; omega

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a000041_R1_H2_R4.H2 := by
  classical
  intro hs hfar hnr t ht
  obtain ⟨cand, hcand⟩ : ∃ C : ℕ → Finset ℕ, C = fun k : ℕ =>
    (range (2^145 * 3^k + 1)).filter fun v : ℕ =>
    (∃ m : ℕ, 0 < m ∧ v = OMA.S_oeis_a000041.a m + 2) ∧ 2^144 ≤ v ∧ v.Coprime 3380195 ∧
    2^144 * 3^k ≤ v * 2^k ∧ 3 * v * 2^k ≤ 4 * (2^144 * 3^k) := ⟨_, rfl⟩
  have mC : ∀ k v, v ∈ cand k → ((∃ m : ℕ, 0 < m ∧ v = OMA.S_oeis_a000041.a m + 2) ∧ 2^144 ≤ v ∧
      v.Coprime 3380195) ∧ 2^144 * 3^k ≤ v * 2^k ∧ 3 * v * 2^k ≤ 4 * (2^144 * 3^k) := by
    intro k v h
    rw [hcand] at h
    obtain ⟨_, h1, h2, h3, h4, h5⟩ := mem_filter.mp h
    exact ⟨⟨h1, h2, h3⟩, h4, h5⟩
  obtain ⟨E, hE⟩ : ∃ E : Finset ℕ → Finset ℕ → Finset (ℕ × ℕ), E = fun A B =>
    (A ×ˢ B).filter fun p => p.1 ∣ p.2 ∨ p.2 ∣ p.1 := ⟨_, rfl⟩
  have mE : ∀ A B p, p ∈ E A B ↔ p ∈ A ×ˢ B ∧ (p.1 ∣ p.2 ∨ p.2 ∣ p.1) := by
    intro A B p; rw [hE]; exact mem_filter
  let near : ℕ → ℕ → Prop := fun i k => (max i k - min i k)^2 ≤ max i k
  have nsymm : ∀ i k, near i k → near k i := by
    intro i k h; simp only [near] at h ⊢; rwa [max_comm, min_comm]
  let blk : ℕ → Finset ℕ := fun k =>
    (cand k).filter fun v => ∃ i < k, ¬ near i k ∧ ∃ u ∈ cand i, u ∣ v
  have hb : ∀ k, (cand k).Nonempty ∧ 2 * (blk k).card ≤ (cand k).card := by
    intro k
    constructor
    · obtain ⟨v, h1, h2, h3, h4, h5⟩ := hs k
      refine ⟨v, ?_⟩
      rw [hcand]
      refine mem_filter.mpr ⟨mem_range.mpr ?_, h1, h2, h3, h4, h5⟩
      have p1 : 1 ≤ 2^k := Nat.one_le_two_pow
      have : v ≤ v * 2^k := Nat.le_mul_of_pos_right v p1
      have : 2^145 = 2 * 2^144 := by norm_num
      rw [this]
      generalize 2^144 = Z at *
      have : 3 * v ≤ 4 * (Z * 3^k) := by nlinarith
      have e : 2 * Z * 3^k = 2 * (Z * 3^k) := by ring
      omega
    · have := hfar k
      simp only at this
      refine le_trans (Nat.mul_le_mul_left 2 (card_le_card ?_)) (by rw [hcand]; exact this)
      intro v hv
      obtain ⟨h1, i, hi, hf, u, hu, d⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨by rw [hcand] at h1; exact h1, i, hi, ?_, u, by rw [hcand] at hu; exact hu, d⟩
      simp only [near, max_eq_right hi.le, min_eq_left hi.le, not_le] at hf
      exact hf
  have hnear : ∀ n, ∀ k < n, ∑ i ∈ ((range n).erase k).filter (fun i => near i k),
      ((E (cand i) (cand k)).card : ℚ) / ((cand i).card * (cand k).card) ≤ 1 / 16 := by
    intro n k hk
    have := hnr n k hk
    rw [hcand, hE]
    convert this using 2
  exact finish mC mE nsymm blk (fun k => by ext v; simp only [blk, mem_filter]) hb
    (fun n k hk => by convert hnear n k hk) t

end OMA.R_oeis_a000041_R1_H2_R4_H2_R1
