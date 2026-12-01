import OMAReductions.R_oeis_a000041_R1_H2_R4
open Finset

namespace A000041.Engine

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

/-- One value from each band: the ratio condition follows from the band edges alone. -/
theorem ratio_of_bands {v lo hi : ℕ → ℕ} (n : ℕ) (hv : ∀ k < n, lo k ≤ v k ∧ v k ≤ hi k)
    (hb : ∀ k, k + 1 < n → hi (k + 1) ≤ 2 * lo k) : ∀ k, k + 1 < n → v (k + 1) ≤ 2 * v k := by
  intro k hk
  have := hv k (by omega); have := hv (k + 1) hk; have := hb k hk
  omega

/-- A large admissible weight for the six-prime core of R4. -/
def Upper (v : ℕ) : Prop :=
  (∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2) ∧ 2^144 ≤ v ∧ v.Coprime 3380195

/-- A finite band system for the target `t`. Only a bound on the top total depends on `t`. -/
def HasSequence (t : ℕ) : Prop := ∃ (n : ℕ) (v : ℕ → ℕ),
  (∀ i < n, Upper (v i)) ∧ (∀ i < n, ∀ j < n, i ≠ j → ¬ v i ∣ v j) ∧
  v 0 ≤ 190717392636042330397782584795588923476632677 + 1 ∧
  (∀ k, k + 1 < n → v (k + 1) ≤ 2 * v k) ∧ t < v 0 + ∑ i ∈ range n, v i

theorem R4_H2_of_sequence
    (h : ∀ t, 190717392636042330397782584795588923476632677 < t → HasSequence t) :
    OMA.R_oeis_a000041_R1_H2_R4.H2 := by
  classical
  intro t ht
  obtain ⟨n, v, hu, ha, h0, hr, htop⟩ := h t ht
  obtain ⟨s, hs, h1, h2⟩ := net n (complete_of_ratio n hr) t htop
  have lt {i} (hi : i ∈ s) : i < n := mem_range.mp (hs hi)
  have inj : Set.InjOn v (s : Set ℕ) := by
    intro i hi j hj e
    by_contra ne
    exact ha i (lt hi) j (lt hj) ne (e ▸ dvd_refl _)
  have tot : ∑ x ∈ s.image v, x = ∑ i ∈ s, v i := sum_image inj
  refine ⟨s.image v, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hu i (lt hi)
  · intro x hx y hy ne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact ha i (lt hi) j (lt hj) fun e => ne (by rw [e])
  · rw [tot]; exact h1
  · rw [tot]; omega

/-- With the core interval, the sequences give all of H2. -/
theorem H2_of_sequence (core : OMA.R_oeis_a000041_R1_H2_R4.H1)
    (h : ∀ t, 190717392636042330397782584795588923476632677 < t → HasSequence t) :
    OMA.R_oeis_a000041_R1.H2 :=
  OMA.R_oeis_a000041_R1_H2_R4.main core (R4_H2_of_sequence h)

section
variable {n : ℕ} (V : Fin n → Finset ℕ) (R : ℕ → ℕ → Prop)

open Classical in
/-- Choices on `S` (value 0 outside `S`) with no conflict between two chosen values. -/
noncomputable def good (S : Finset (Fin n)) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i => if i ∈ S then V i else {0}).filter
    fun f => ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ R (f i) (f j)

open Classical in
noncomputable def edges (A B : Finset ℕ) : Finset (ℕ × ℕ) := (A ×ˢ B).filter fun p => R p.1 p.2

variable {V R}

theorem mem_good {S : Finset (Fin n)} {f : Fin n → ℕ} : f ∈ good V R S ↔
    (∀ i ∈ S, f i ∈ V i) ∧ (∀ i, i ∉ S → f i = 0) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ R (f i) (f j) := by
  classical
  unfold good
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

theorem good_empty : (good V R ∅).card = 1 := by
  rw [card_eq_one]
  refine ⟨fun _ => 0, ?_⟩
  ext f
  rw [mem_good, mem_singleton]
  constructor
  · rintro ⟨_, h, _⟩; funext i; exact h i (by simp)
  · rintro rfl; simp

/-- Fixing one chosen value costs at least the freedom of that band. -/
theorem card_fixed (S : Finset (Fin n)) {i : Fin n} (hi : i ∈ S) (u : ℕ) :
    ((good V R S).filter fun f => f i = u).card ≤ (good V R (S.erase i)).card := by
  classical
  refine card_le_card_of_injOn (fun f => Function.update f i 0) ?_ ?_
  · intro f hf
    obtain ⟨h1, h2, h3⟩ := mem_good.mp (mem_filter.mp hf).1
    refine mem_good.mpr ⟨fun k hk => ?_, fun k hk => ?_, fun k hk l hl ne => ?_⟩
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

theorem extend_count (hsymm : ∀ u v, R u v → R v u) (S : Finset (Fin n)) {j : Fin n} (hj : j ∉ S) :
    (good V R S).card * (V j).card ≤ (good V R (insert j S)).card +
      ∑ i ∈ S, (edges R (V i) (V j)).card * (good V R (S.erase i)).card := by
  classical
  let P := (good V R S) ×ˢ (V j)
  let ok : (Fin n → ℕ) × ℕ → Prop := fun p => ∀ i ∈ S, ¬ R (p.1 i) p.2
  have split : P.card = (P.filter ok).card + (P.filter fun p => ¬ ok p).card :=
    (card_filter_add_card_filter_not ok).symm
  have h1 : (P.filter ok).card ≤ (good V R (insert j S)).card := by
    refine card_le_card_of_injOn (fun p => Function.update p.1 j p.2) ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
      obtain ⟨hf, hv⟩ := mem_product.mp hp1
      obtain ⟨a1, a2, a3⟩ := mem_good.mp hf
      have nej {k} (hk : k ∈ S) : k ≠ j := fun e => hj (e ▸ hk)
      refine mem_good.mpr ⟨fun k hk => ?_, fun k hk => ?_, fun k hk l hl ne => ?_⟩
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
      have zp := (mem_good.mp (mem_product.mp (mem_filter.mp hp).1).1).2.1 j hj
      have zq := (mem_good.mp (mem_product.mp (mem_filter.mp hq).1).1).2.1 j hj
      refine Prod.ext ?_ ?_
      · funext k
        by_cases ek : k = j
        · subst ek; rw [zp, zq]
        · have := congrFun e k
          simpa only [Function.update_of_ne ek] using this
      · have := congrFun e j
        simpa using this
  have h2 : (P.filter fun p => ¬ ok p).card ≤
      ∑ i ∈ S, (edges R (V i) (V j)).card * (good V R (S.erase i)).card := by
    have sub : (P.filter fun p => ¬ ok p) ⊆ S.biUnion fun i =>
        (edges R (V i) (V j)).biUnion fun e =>
          ((good V R S).filter fun f => f i = e.1) ×ˢ {e.2} := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
      obtain ⟨hf, hv⟩ := mem_product.mp hp1
      simp only [ok, not_forall, not_not] at hp2
      obtain ⟨i, hi, r⟩ := hp2
      refine mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr ⟨(p.1 i, p.2), ?_, ?_⟩⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_good.mp hf).1 i hi, hv⟩, r⟩
      · exact mem_product.mpr ⟨mem_filter.mpr ⟨hf, rfl⟩, mem_singleton_self _⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun i hi => ?_))
    refine card_biUnion_le.trans ?_
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun e _ => ?_
    rw [card_product, card_singleton, mul_one]
    exact card_fixed S hi e.1
  have : P.card = (good V R S).card * (V j).card := card_product _ _
  omega

/-- Weighted local lemma for one choice from each band (Rosenfeld counting). -/
theorem transversal (hsymm : ∀ u v, R u v → R v u) (β : Fin n → ℚ) (hβ : ∀ i, 0 < β i)
    (h : ∀ j, β j + ∑ i ∈ univ.erase j, ((edges R (V i) (V j)).card : ℚ) / β i ≤ (V j).card) :
    ∃ f : Fin n → ℕ, (∀ i, f i ∈ V i) ∧ ∀ i j, i ≠ j → ¬ R (f i) (f j) := by
  classical
  have step : ∀ m : ℕ, ∀ S : Finset (Fin n), S.card = m → ∀ j, j ∉ S →
      β j * (good V R S).card ≤ ((good V R (insert j S)).card : ℚ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro S hS j hj
      have er : ∀ i ∈ S, ((good V R (S.erase i)).card : ℚ) ≤ (good V R S).card / β i := by
        intro i hi
        have := ih (S.erase i).card (by rw [← hS]; exact card_erase_lt_of_mem hi) _ rfl i
          (notMem_erase i S)
        rw [insert_erase hi] at this
        rw [le_div_iff₀ (hβ i)]; linarith
      have hc : ((good V R S).card : ℚ) * (V j).card ≤ (good V R (insert j S)).card +
          ∑ i ∈ S, ((edges R (V i) (V j)).card : ℚ) * (good V R (S.erase i)).card := by
        exact_mod_cast extend_count hsymm S hj
      have hs : ∑ i ∈ S, ((edges R (V i) (V j)).card : ℚ) * (good V R (S.erase i)).card ≤
          (good V R S).card * ∑ i ∈ univ.erase j, ((edges R (V i) (V j)).card : ℚ) / β i := by
        rw [mul_sum]
        refine (sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (er i hi) (Nat.cast_nonneg _)).trans ?_
        refine (sum_le_sum_of_subset_of_nonneg (t := univ.erase j)
          (fun i hi => mem_erase.mpr ⟨fun e => hj (e ▸ hi), mem_univ _⟩) fun i _ _ => ?_).trans
          (sum_le_sum fun i _ => le_of_eq (by ring))
        have := hβ i
        positivity
      have hm := mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg (α := ℚ) (good V R S).card)
      rw [mul_add] at hm
      linarith
  have pos : ∀ S : Finset (Fin n), 0 < ((good V R S).card : ℚ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [good_empty]; norm_num
    | insert j S hj ih => exact (mul_pos (hβ j) ih).trans_le (step _ S rfl j hj)
  obtain ⟨f, hf⟩ := card_pos.mp (Nat.cast_pos.mp (pos univ))
  obtain ⟨h1, _, h3⟩ := mem_good.mp hf
  exact ⟨f, fun i => h1 i (mem_univ _), fun i j ne => h3 i (mem_univ _) j (mem_univ _) ne⟩

/-- The usual form: total edge density at each band at most one quarter. -/
theorem transversal_quarter (hsymm : ∀ u v, R u v → R v u) (hV : ∀ i, (V i).Nonempty)
    (h : ∀ j, ∑ i ∈ univ.erase j,
      ((edges R (V i) (V j)).card : ℚ) / ((V i).card * (V j).card) ≤ 1 / 4) :
    ∃ f : Fin n → ℕ, (∀ i, f i ∈ V i) ∧ ∀ i j, i ≠ j → ¬ R (f i) (f j) := by
  have c (i) : (0 : ℚ) < (V i).card := by exact_mod_cast card_pos.mpr (hV i)
  refine transversal hsymm (fun i => (V i).card / 2) (fun i => half_pos (c i)) fun j => ?_
  have e : ∑ i ∈ univ.erase j, ((edges R (V i) (V j)).card : ℚ) / ((V i).card / 2) =
      2 * (V j).card * ∑ i ∈ univ.erase j,
        ((edges R (V i) (V j)).card : ℚ) / ((V i).card * (V j).card) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have := (c i).ne'; have := (c j).ne'
    field_simp
  rw [e]
  nlinarith [h j, c j]
end

/-- Weights in band `k`: between `2^144 * (3/2)^k` and `4/3` times that. -/
noncomputable def bound (k : ℕ) : ℕ := 2^145 * 3^k

open Classical in
noncomputable def cand (k : ℕ) : Finset ℕ :=
  (range (bound k + 1)).filter fun v =>
    Upper v ∧ 2^144 * 3^k ≤ v * 2^k ∧ 3 * v * 2^k ≤ 4 * (2^144 * 3^k)

def Conf (u v : ℕ) : Prop := u ∣ v ∨ v ∣ u

open Classical in
/-- Candidates of band `k` with a divisor among the candidates of a far lower band. -/
noncomputable def blocked (near : ℕ → ℕ → Prop) (k : ℕ) : Finset ℕ :=
  (cand k).filter fun v => ∃ i < k, ¬ near i k ∧ ∃ u ∈ cand i, u ∣ v

open Classical in
/-- The single missing statement. It does not mention sums or targets. -/
def Missing : Prop := ∃ near : ℕ → ℕ → Prop, (∀ i k, near i k → near k i) ∧
  (∀ k, (cand k).Nonempty ∧ 2 * (blocked near k).card ≤ (cand k).card) ∧
  ∀ n, ∀ k < n, ∑ i ∈ ((range n).erase k).filter (fun i => near i k),
    ((edges Conf (cand i) (cand k)).card : ℚ) / ((cand i).card * (cand k).card) ≤ 1 / 16

theorem mem_cand {k v : ℕ} (h : v ∈ cand k) :
    Upper v ∧ 2^144 * 3^k ≤ v * 2^k ∧ 3 * v * 2^k ≤ 4 * (2^144 * 3^k) := by
  classical
  unfold cand at h
  exact (mem_filter.mp h).2

theorem ratio_cand {k u v : ℕ} (hu : u ∈ cand k) (hv : v ∈ cand (k + 1)) : v ≤ 2 * u := by
  have h1 := (mem_cand hu).2.1
  have h2 := (mem_cand hv).2.2
  rw [pow_succ 3 k, pow_succ 2 k] at h2
  have hp : 0 < 2^k := by positivity
  refine Nat.le_of_mul_le_mul_right (c := 2^k) ?_ hp
  generalize 2^144 = C at *
  generalize 3^k = A at *
  generalize 2^k = B at *
  nlinarith

theorem lt_cand_succ {k u v : ℕ} (hu : u ∈ cand k) (hv : 2^144 * 3^(k+1) ≤ v * 2^(k+1)) : u < v := by
  have h1 := (mem_cand hu).2.2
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

theorem lt_cand {i k u v : ℕ} (hik : i < k) (hu : u ∈ cand i) (hv : v ∈ cand k) : u < v :=
  lt_cand_succ hu (lo_mono hik (mem_cand hv).2.1)

theorem sequence_of_missing (hm : Missing) (t : ℕ) : HasSequence t := by
  classical
  obtain ⟨near, nsymm, hb, hnear⟩ := hm
  let n := t + 1
  let V : ℕ → Finset ℕ := fun k => cand k \ blocked near k
  have Vsub (k) : V k ⊆ cand k := sdiff_subset
  have bsub (k) : blocked near k ⊆ cand k := by unfold blocked; exact filter_subset _ _
  have Vcard (k) : (cand k).card ≤ 2 * (V k).card := by
    have h1 : (V k).card = (cand k).card - (blocked near k).card := card_sdiff_of_subset (bsub k)
    have := (hb k).2
    omega
  have cpos (k) : 0 < (cand k).card := card_pos.mpr (hb k).1
  have Vne (k) : (V k).Nonempty := card_pos.mp (by have := Vcard k; have := cpos k; omega)
  have far0 : ∀ i k, i ≠ k → ¬ near i k → edges Conf (V i) (V k) = ∅ := by
    intro i k ne hf
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨u, v⟩ hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp hp1
    have hu' := Vsub i hu
    have hv' := Vsub k hv
    have pu : 0 < u := lt_of_lt_of_le (by positivity) (mem_cand hu').1.2.1
    have pv : 0 < v := lt_of_lt_of_le (by positivity) (mem_cand hv').1.2.1
    rcases lt_or_gt_of_ne ne with lt | lt
    · have huv := lt_cand lt hu' hv'
      rcases hp2 with d | d
      · exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hv', i, lt, hf, u, hu', d⟩)
      · exact absurd (Nat.le_of_dvd pu d) (by simp only at huv ⊢; omega)
    · have huv := lt_cand lt hv' hu'
      rcases hp2 with d | d
      · exact absurd (Nat.le_of_dvd pv d) (by simp only at huv ⊢; omega)
      · exact (mem_sdiff.mp hu).2
          (mem_filter.mpr ⟨hu', k, lt, fun h => hf (nsymm _ _ h), v, hv', d⟩)
  have key : ∀ k < n, ∑ i ∈ (range n).erase k,
      ((edges Conf (V i) (V k)).card : ℚ) / ((V i).card * (V k).card) ≤ 1 / 4 := by
    intro k hk
    have h16 := hnear n k hk
    rw [← sum_filter_add_sum_filter_not ((range n).erase k) (fun i => near i k)]
    have z : ∑ i ∈ ((range n).erase k).filter (fun i => ¬ near i k),
        ((edges Conf (V i) (V k)).card : ℚ) / ((V i).card * (V k).card) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      obtain ⟨h1, h2⟩ := mem_filter.mp hi
      rw [far0 i k (ne_of_mem_erase h1) h2]; simp
    rw [z, add_zero]
    calc _ ≤ ∑ i ∈ ((range n).erase k).filter (fun i => near i k),
          4 * (((edges Conf (cand i) (cand k)).card : ℚ) / ((cand i).card * (cand k).card)) := by
          refine sum_le_sum fun i _ => ?_
          have e1 : ((edges Conf (V i) (V k)).card : ℚ) ≤ (edges Conf (cand i) (cand k)).card := by
            exact_mod_cast card_le_card (by
              unfold edges
              exact filter_subset_filter _ (product_subset_product (Vsub i) (Vsub k)))
          have a1 : ((cand i).card : ℚ) ≤ 2 * (V i).card := by exact_mod_cast Vcard i
          have a2 : ((cand k).card : ℚ) ≤ 2 * (V k).card := by exact_mod_cast Vcard k
          have c1 : (0 : ℚ) < (cand i).card := by exact_mod_cast cpos i
          have c2 : (0 : ℚ) < (cand k).card := by exact_mod_cast cpos k
          have d1 : (0 : ℚ) < (V i).card := by linarith
          have d2 : (0 : ℚ) < (V k).card := by linarith
          rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos d1 d2) (mul_pos c1 c2)]
          have b : ((cand i).card : ℚ) * (cand k).card ≤ 4 * ((V i).card * (V k).card) := by
            nlinarith
          have e0 : (0 : ℚ) ≤ (edges Conf (V i) (V k)).card := Nat.cast_nonneg _
          calc ((edges Conf (V i) (V k)).card : ℚ) * ((cand i).card * (cand k).card)
              ≤ (edges Conf (V i) (V k)).card * (4 * ((V i).card * (V k).card)) :=
                mul_le_mul_of_nonneg_left b e0
            _ ≤ (edges Conf (cand i) (cand k)).card * (4 * ((V i).card * (V k).card)) :=
                mul_le_mul_of_nonneg_right e1 (by positivity)
            _ = _ := by ring
      _ ≤ 1 / 4 := by rw [← mul_sum]; linarith
  have fin : ∀ j : Fin n, ∑ i ∈ univ.erase j,
      ((edges Conf (V i) (V j)).card : ℚ) / ((V i).card * (V j).card) ≤ 1 / 4 := by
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
  obtain ⟨f, hf, hc⟩ := transversal_quarter (V := fun i : Fin n => V i) (R := Conf)
    (fun u v h => h.symm) (fun i => Vne i) fin
  let v : ℕ → ℕ := fun i => if h : i < n then f ⟨i, h⟩ else 0
  have hv (i) (h : i < n) : v i = f ⟨i, h⟩ := dif_pos h
  have vc (i) (h : i < n) : v i ∈ cand i := by rw [hv i h]; exact Vsub i (hf ⟨i, h⟩)
  refine ⟨n, v, fun i hi => (mem_cand (vc i hi)).1, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj ne d
    rw [hv i hi, hv j hj] at d
    exact hc ⟨i, hi⟩ ⟨j, hj⟩ (fun e => ne (congrArg Fin.val e)) (Or.inl d)
  · have := (mem_cand (vc 0 (by omega))).2.2
    simp only [pow_zero, mul_one] at this
    omega
  · intro k hk
    exact ratio_cand (vc k (by omega)) (vc (k + 1) hk)
  · have : ∑ i ∈ range n, 1 ≤ ∑ i ∈ range n, v i := by
      refine sum_le_sum fun i hi => ?_
      have := (mem_cand (vc i (mem_range.mp hi))).1.2.1
      exact le_trans (by norm_num) this
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at this
    omega

theorem H2_of_missing (core : OMA.R_oeis_a000041_R1_H2_R4.H1) (hm : Missing) :
    OMA.R_oeis_a000041_R1.H2 :=
  H2_of_sequence core fun t _ => sequence_of_missing hm t

end A000041.Engine
#print axioms A000041.Engine.H2_of_missing
