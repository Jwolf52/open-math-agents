import E41Mod

namespace A000041.E42
open Finset Classical A000041.E39 A000041.E40

/-! ## Few divisors: pairwise small gcds bound the number of divisors -/

theorem gcd_lcm_le (a c : ℕ) (ha : 0 < a) (S : Finset ℕ) (hS : ∀ s ∈ S, Nat.gcd a s ≤ c) :
    Nat.gcd a (S.lcm id) ≤ c ^ S.card := by
  have key : Nat.gcd a (S.lcm id) ∣ ∏ s ∈ S, Nat.gcd a s := by
    clear hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert s S hs ih =>
      rw [lcm_insert, prod_insert hs]
      have h1 : Nat.gcd a (GCDMonoid.lcm (id s) (S.lcm id)) ∣ Nat.gcd a (s * S.lcm id) :=
        Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.lcm_dvd_mul s (S.lcm id))
      exact h1.trans ((Nat.gcd_mul_right_dvd_mul_gcd a s (S.lcm id)).trans
        (mul_dvd_mul (dvd_refl _) ih))
  have pos : 0 < ∏ s ∈ S, Nat.gcd a s := prod_pos fun s _ => Nat.gcd_pos_of_pos_left _ ha
  refine (Nat.le_of_dvd pos key).trans ?_
  exact prod_le_pow_card _ _ _ hS

theorem prod_le_lcm (c : ℕ) (S : Finset ℕ) (hpos : ∀ s ∈ S, 0 < s)
    (hS : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → Nat.gcd s t ≤ c) :
    ∏ s ∈ S, s ≤ S.lcm id * c ^ (S.card * (S.card - 1) / 2) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ih' := ih (fun s hs => hpos s (mem_insert_of_mem hs))
      (fun s hs t ht => hS s (mem_insert_of_mem hs) t (mem_insert_of_mem ht))
    have hg := gcd_lcm_le a c (hpos a (mem_insert_self _ _)) S (fun s hs =>
      hS a (mem_insert_self _ _) s (mem_insert_of_mem hs) fun e => ha (e ▸ hs))
    have e : (S.card + 1) * (S.card + 1 - 1) / 2 = S.card * (S.card - 1) / 2 + S.card := by
      rcases S.card with _ | r
      · rfl
      · have : (r + 1 + 1) * (r + 1 + 1 - 1) = (r + 1) * (r + 1 - 1) + (r + 1) * 2 := by
          simp only [Nat.add_sub_cancel]; ring
        rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
    rw [prod_insert ha, card_insert_of_notMem ha, e, pow_add, lcm_insert]
    have hl : Nat.gcd a (S.lcm id) * Nat.lcm a (S.lcm id) = a * S.lcm id := Nat.gcd_mul_lcm _ _
    calc a * ∏ s ∈ S, s ≤ a * (S.lcm id * c ^ (S.card * (S.card - 1) / 2)) :=
          Nat.mul_le_mul_left _ ih'
      _ = Nat.gcd a (S.lcm id) * (Nat.lcm a (S.lcm id) * c ^ (S.card * (S.card - 1) / 2)) := by
          rw [← mul_assoc, ← hl, mul_assoc]
      _ ≤ c ^ S.card * (Nat.lcm a (S.lcm id) * c ^ (S.card * (S.card - 1) / 2)) :=
          Nat.mul_le_mul_right _ hg
      _ = _ := by
          change _ = Nat.lcm a (S.lcm id) * _
          ring

theorem few_divisors {w y b H R : ℕ} (hw0 : 0 < w) (hw : w < 2 ^ H) (S : Finset ℕ)
    (hd : ∀ s ∈ S, s ∣ w) (hy : ∀ s ∈ S, 2 ^ y ≤ s)
    (hS : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → Nat.gcd s t ≤ 2 ^ b)
    (hR : H + b * ((R + 1) * R / 2) ≤ y * (R + 1)) : S.card ≤ R := by
  by_contra hc
  obtain ⟨U, hU, hcard⟩ := exists_subset_card_eq (show R + 1 ≤ S.card by omega)
  have h1 := prod_le_lcm (2 ^ b) U (fun s hs => lt_of_lt_of_le (by positivity) (hy s (hU hs)))
    (fun s hs t ht => hS s (hU hs) t (hU ht))
  have h2 : U.lcm id ≤ w := Nat.le_of_dvd hw0 (Finset.lcm_dvd fun s hs => hd s (hU hs))
  have h3 : (2 ^ y) ^ (R + 1) ≤ ∏ s ∈ U, s := by
    rw [← hcard]; exact pow_card_le_prod _ _ _ fun s hs => hy s (hU hs)
  rw [hcard, Nat.add_sub_cancel] at h1
  have h4 : 2 ^ (y * (R + 1)) < 2 ^ (H + b * ((R + 1) * R / 2)) := by
    rw [pow_mul 2 y (R + 1), pow_add 2 H, pow_mul 2 b]
    calc (2 ^ y) ^ (R + 1) ≤ U.lcm id * (2 ^ b) ^ ((R + 1) * R / 2) := h3.trans h1
      _ ≤ w * (2 ^ b) ^ ((R + 1) * R / 2) := Nat.mul_le_mul_right _ h2
      _ < 2 ^ H * (2 ^ b) ^ ((R + 1) * R / 2) := Nat.mul_lt_mul_of_pos_right hw (by positivity)
  exact absurd h4 (not_lt.mpr (Nat.pow_le_pow_right (by norm_num) hR))

/-! ## The conditions -/

/-- Size group of a block. -/
def grp (k : ℕ) : ℕ := Nat.log 2 k

/-- Block `i` is tiny for block `k`: it is below the start, or it has a coin at most the gcd bound. -/
def Tiny (K0 : ℕ) (b : ℕ → ℕ) (i k : ℕ) : Prop := i < K0 ∨ ∃ d ∈ band i, d ≤ 2 ^ b (grp k)

/-- Coins of block `k` that no coin of a tiny block divides. -/
noncomputable def rest (K0 : ℕ) (b : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (band k).filter fun v => ∀ i < k, Tiny K0 b i k → ∀ x ∈ band i, ¬ x ∣ v

/-- Condition O: two different coins of one size group have a gcd of at most `2^b`. -/
def CondO (K0 : ℕ) (b : ℕ → ℕ) : Prop := ∀ k k', K0 ≤ k → K0 ≤ k' → grp k = grp k' →
  ∀ w ∈ band k, ∀ w' ∈ band k', w ≠ w' → Nat.gcd w w' ≤ 2 ^ b (grp k)

/-- Condition E: after deletion of the multiples of tiny coins AND of all coins of blocks below `K0`,
at least `τ` coins are left. Near `K0` this is a strong condition. See E43 for the two parts. -/
def CondE (K0 : ℕ) (b τ : ℕ → ℕ) : Prop := ∀ k, K0 ≤ k → τ (grp k) ≤ (rest K0 b k).card

/-- Bridge: a choice for the blocks below the start. -/
def Bridge (K0 : ℕ) : Prop := ∃ c : ℕ → ℕ, (∀ k < K0, c k ∈ band k) ∧
  ∀ i k, i < k → k < K0 → ¬ c i ∣ c k

/-- Numbers only: sizes of coins, sizes of blocks and one sum. No arithmetic of p(n) mod d. -/
structure Numbers (K0 : ℕ) (b τ y H : ℕ → ℕ) (μ : ℕ → ℕ → ℚ) : Prop where
  pos : ∀ j, 0 < τ j
  low : ∀ k, K0 ≤ k → ∀ x ∈ band k, 2 ^ y (grp k) ≤ x
  high : ∀ k, K0 ≤ k → ∀ x ∈ band k, x < 2 ^ H (grp k)
  part : ∀ j g, j < g → (∃ R : ℕ, H g + b j * ((R + 1) * R / 2) ≤ y j * (R + 1) ∧
    (R : ℚ) / τ j ≤ μ j g) ∨ (2 ^ j : ℚ) / τ g ≤ μ j g
  sum : ∀ g G, ∑ j ∈ range g, μ j g + ∑ j ∈ Ico g G, 1 / (τ j : ℚ) ≤ 1 / 4

section
variable {K0 : ℕ} {b τ y H : ℕ → ℕ} {μ : ℕ → ℕ → ℚ}

theorem rest_sub (k : ℕ) : rest K0 b k ⊆ band k := by unfold rest; exact filter_subset _ _

theorem coin_pos {k x : ℕ} (hx : x ∈ band k) : 0 < x := by
  obtain ⟨m, _, _, rfl⟩ := mem_band.mp hx
  rw [u_def]; exact Nat.succ_pos _

/-- A coin of a block that is not tiny divides at most one coin of a size group. -/
theorem one_multiple (hO : CondO K0 b) {i k k' : ℕ} (hk : K0 ≤ k) (hk' : K0 ≤ k')
    (hg : grp k = grp k') (ht : ¬ Tiny K0 b i k) {x w w' : ℕ} (hx : x ∈ band i)
    (hw : w ∈ band k) (hw' : w' ∈ band k') (h1 : x ∣ w) (h2 : x ∣ w') : w = w' := by
  by_contra ne
  have h3 := hO k k' hk hk' hg w hw w' hw' ne
  have h4 := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (coin_pos hw)) (Nat.dvd_gcd h1 h2)
  exact ht (Or.inr ⟨x, hx, h4.trans h3⟩)

/-- Coins of the same size group do not divide each other, if the lower block is not tiny. -/
theorem same_group (hO : CondO K0 b) {i k : ℕ} (hi : K0 ≤ i) (hik : i < k)
    (hg : grp i = grp k) (ht : ¬ Tiny K0 b i k) {x w : ℕ} (hx : x ∈ band i) (hw : w ∈ band k) :
    ¬ x ∣ w := by
  intro d
  have ne : x ≠ w := ne_of_lt (band_lt i k hik x hx w hw)
  have h3 := hO i k hi (hi.trans hik.le) hg x hx w hw ne
  rw [Nat.gcd_eq_left d, hg] at h3
  exact ht (Or.inr ⟨x, hx, h3⟩)

/-- Number of pairs `x ∣ w` with `x` in block `i` and `w` in block `k`. -/
noncomputable def pr (K0 : ℕ) (b : ℕ → ℕ) (i k : ℕ) : Finset (ℕ × ℕ) :=
  (rest K0 b i ×ˢ rest K0 b k).filter fun p => p.1 ∣ p.2

theorem pr_empty_of_tiny {i k : ℕ} (hik : i < k) (ht : Tiny K0 b i k) : pr K0 b i k = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨x, w⟩ hp
  obtain ⟨h1, h2⟩ := mem_filter.mp hp
  obtain ⟨hx, hw⟩ := mem_product.mp h1
  exact (mem_filter.mp hw).2 i hik ht x (rest_sub _ hx) h2

theorem blocks_in_group (j n : ℕ) : ((range n).filter fun i => grp i = j ∧ 0 < i).card ≤ 2 ^ j := by
  have sub : ((range n).filter fun i => grp i = j ∧ 0 < i) ⊆ Ico (2 ^ j) (2 ^ (j + 1)) := by
    intro i hi
    obtain ⟨_, hg, h0⟩ := mem_filter.mp hi
    unfold grp at hg
    rw [← hg]
    exact mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) i⟩
  refine (card_le_card sub).trans ?_
  rw [Nat.card_Ico, pow_succ]; omega

theorem disj {i k : ℕ} (h : i ≠ k) : Disjoint (rest K0 b i) (rest K0 b k) := by
  rw [disjoint_left]
  intro x hx hx'
  rcases lt_or_gt_of_ne h with lt | lt
  · exact lt_irrefl x (band_lt i k lt x (rest_sub _ hx) x (rest_sub _ hx'))
  · exact lt_irrefl x (band_lt k i lt x (rest_sub _ hx') x (rest_sub _ hx))

theorem size_pos (hN : Numbers K0 b τ y H μ) (hE : CondE K0 b τ) {k : ℕ} (hk : K0 ≤ k) :
    (0 : ℚ) < (rest K0 b k).card := by
  have := hN.pos (grp k); have := hE k hk
  exact_mod_cast (by omega : 0 < (rest K0 b k).card)

/-- Lower blocks of one group, first bound: few divisors. -/
theorem low_bound1 (hN : Numbers K0 b τ y H μ) (hO : CondO K0 b) (hE : CondE K0 b τ)
    {j k R : ℕ} (hk : K0 ≤ k) (hR : H (grp k) + b j * ((R + 1) * R / 2) ≤ y j * (R + 1))
    (G : Finset ℕ) (hG : ∀ i ∈ G, K0 ≤ i ∧ i < k ∧ grp i = j) :
    ∑ i ∈ G, ((pr K0 b i k).card : ℚ) / ((rest K0 b i).card * (rest K0 b k).card) ≤
      (R : ℚ) / τ j := by
  have tk := size_pos hN hE hk
  have tj : (0 : ℚ) < τ j := by exact_mod_cast hN.pos j
  have total : ∑ i ∈ G, (pr K0 b i k).card ≤ (rest K0 b k).card * R := by
    have e : ∀ i ∈ G, (pr K0 b i k).card =
        ∑ w ∈ rest K0 b k, ((rest K0 b i).filter fun x => x ∣ w).card := by
      intro i _
      unfold pr
      rw [card_filter, sum_product_right]
      exact sum_congr rfl fun w _ => (card_filter _ _).symm
    rw [sum_congr rfl e, sum_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun w hw => ?_
    have hwb := rest_sub _ hw
    have hd : (G : Set ℕ).PairwiseDisjoint fun i => (rest K0 b i).filter fun x => x ∣ w := by
      intro i _ i' _ ne
      exact (disj ne).mono (filter_subset _ _) (filter_subset _ _)
    rw [← card_biUnion hd]
    refine few_divisors (coin_pos hwb) (hN.high k hk w hwb) _ ?_ ?_ ?_ hR
    · intro s hs
      obtain ⟨i, _, h⟩ := mem_biUnion.mp hs
      exact (mem_filter.mp h).2
    · intro s hs
      obtain ⟨i, hi, h⟩ := mem_biUnion.mp hs
      obtain ⟨h1, _, h3⟩ := hG i hi
      have := hN.low i h1 s (rest_sub _ (mem_filter.mp h).1)
      rwa [h3] at this
    · intro s hs t ht ne
      obtain ⟨i, hi, h⟩ := mem_biUnion.mp hs
      obtain ⟨i', hi', h'⟩ := mem_biUnion.mp ht
      obtain ⟨h1, _, h3⟩ := hG i hi
      obtain ⟨h1', _, h3'⟩ := hG i' hi'
      have := hO i i' h1 h1' (h3.trans h3'.symm) s (rest_sub _ (mem_filter.mp h).1) t
        (rest_sub _ (mem_filter.mp h').1) ne
      rwa [h3] at this
  calc _ ≤ ∑ i ∈ G, ((pr K0 b i k).card : ℚ) / (τ j * (rest K0 b k).card) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨h1, _, h3⟩ := hG i hi
        have hs : (τ j : ℚ) ≤ (rest K0 b i).card := by
          have := hE i h1; rw [h3] at this; exact_mod_cast this
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos tj tk)
          (mul_le_mul_of_nonneg_right hs tk.le)
    _ = ((∑ i ∈ G, (pr K0 b i k).card : ℕ) : ℚ) / (τ j * (rest K0 b k).card) := by
        rw [← sum_div]; push_cast; rfl
    _ ≤ (((rest K0 b k).card * R : ℕ) : ℚ) / (τ j * (rest K0 b k).card) :=
        div_le_div_of_nonneg_right (by exact_mod_cast total) (mul_pos tj tk).le
    _ = _ := by
        push_cast
        have := tk.ne'; have := tj.ne'
        field_simp

/-- Lower blocks of one group, second bound: each coin has at most one multiple in block `k`. -/
theorem low_bound2 (hN : Numbers K0 b τ y H μ) (hO : CondO K0 b) (hE : CondE K0 b τ)
    {j k n : ℕ} (hk : K0 ≤ k) (h0 : 0 < K0) (G : Finset ℕ) (hn : G ⊆ range n)
    (hG : ∀ i ∈ G, K0 ≤ i ∧ i < k ∧ grp i = j) :
    ∑ i ∈ G, ((pr K0 b i k).card : ℚ) / ((rest K0 b i).card * (rest K0 b k).card) ≤
      (2 ^ j : ℚ) / τ (grp k) := by
  have tk := size_pos hN hE hk
  have tg : (0 : ℚ) < τ (grp k) := by exact_mod_cast hN.pos (grp k)
  have each : ∀ i ∈ G, ((pr K0 b i k).card : ℚ) / ((rest K0 b i).card * (rest K0 b k).card) ≤
      1 / τ (grp k) := by
    intro i hi
    obtain ⟨h1, h2, _⟩ := hG i hi
    have ti := size_pos hN hE h1
    have hc : (pr K0 b i k).card ≤ (rest K0 b i).card := by
      by_cases ht : Tiny K0 b i k
      · rw [pr_empty_of_tiny h2 ht]; simp
      · refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq e => ?_)
        · exact (mem_product.mp (mem_filter.mp hp).1).1
        · obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
          obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
          obtain ⟨a1, a2⟩ := mem_product.mp hp1
          obtain ⟨b1, b2⟩ := mem_product.mp hq1
          refine Prod.ext e ?_
          rw [← e] at hq2
          exact one_multiple hO hk hk rfl ht (rest_sub _ a1) (rest_sub _ a2) (rest_sub _ b2) hp2 hq2
    have hs : (τ (grp k) : ℚ) ≤ (rest K0 b k).card := by exact_mod_cast hE k hk
    rw [div_le_div_iff₀ (mul_pos ti tk) tg]
    have hc' : ((pr K0 b i k).card : ℚ) ≤ (rest K0 b i).card := by exact_mod_cast hc
    nlinarith
  have hcard : G.card ≤ 2 ^ j := by
    refine (card_le_card fun i hi => ?_).trans (blocks_in_group j n)
    obtain ⟨h1, _, h3⟩ := hG i hi
    exact mem_filter.mpr ⟨hn hi, h3, by omega⟩
  calc _ ≤ ∑ _i ∈ G, (1 : ℚ) / τ (grp k) := sum_le_sum each
    _ = G.card * (1 / τ (grp k)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ j * (1 / τ (grp k)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hcard
    _ = _ := by ring

/-- Higher blocks of one group: each coin has at most one multiple in the group. -/
theorem high_bound (hN : Numbers K0 b τ y H μ) (hO : CondO K0 b) (hE : CondE K0 b τ)
    {j k : ℕ} (hk : K0 ≤ k) (G : Finset ℕ) (hG : ∀ i ∈ G, k < i ∧ grp i = j) :
    ∑ i ∈ G, ((pr K0 b k i).card : ℚ) / ((rest K0 b k).card * (rest K0 b i).card) ≤
      (1 : ℚ) / τ j := by
  have tk := size_pos hN hE hk
  have tj : (0 : ℚ) < τ j := by exact_mod_cast hN.pos j
  have total : ∑ i ∈ G, (pr K0 b k i).card ≤ (rest K0 b k).card := by
    have e : ∀ i ∈ G, (pr K0 b k i).card =
        ∑ x ∈ rest K0 b k, ((rest K0 b i).filter fun w => x ∣ w).card := by
      intro i _
      unfold pr
      rw [card_filter, sum_product]
      exact sum_congr rfl fun w _ => (card_filter _ _).symm
    rw [sum_congr rfl e, sum_comm, card_eq_sum_ones]
    refine sum_le_sum fun x hx => ?_
    have hd : (G : Set ℕ).PairwiseDisjoint fun i => (rest K0 b i).filter fun w => x ∣ w := by
      intro i _ i' _ ne
      exact (disj ne).mono (filter_subset _ _) (filter_subset _ _)
    rw [← card_biUnion hd, card_le_one]
    intro w hw w' hw'
    obtain ⟨i, hi, h⟩ := mem_biUnion.mp hw
    obtain ⟨i', hi', h'⟩ := mem_biUnion.mp hw'
    obtain ⟨g1, g2⟩ := hG i hi
    obtain ⟨g1', g2'⟩ := hG i' hi'
    obtain ⟨a1, a2⟩ := mem_filter.mp h
    obtain ⟨b1, b2⟩ := mem_filter.mp h'
    by_cases ht : Tiny K0 b k i
    · exact absurd a2 ((mem_filter.mp a1).2 k g1 ht x (rest_sub _ hx))
    · exact one_multiple hO (by omega) (by omega) (g2.trans g2'.symm) ht (rest_sub _ hx)
        (rest_sub _ a1) (rest_sub _ b1) a2 b2
  calc _ ≤ ∑ i ∈ G, ((pr K0 b k i).card : ℚ) / ((rest K0 b k).card * τ j) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨h1, h3⟩ := hG i hi
        have hs : (τ j : ℚ) ≤ (rest K0 b i).card := by
          have := hE i (by omega); rw [h3] at this; exact_mod_cast this
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos tk tj)
          (mul_le_mul_of_nonneg_left hs tk.le)
    _ = ((∑ i ∈ G, (pr K0 b k i).card : ℕ) : ℚ) / ((rest K0 b k).card * τ j) := by
        rw [← sum_div]; push_cast; rfl
    _ ≤ ((rest K0 b k).card : ℚ) / ((rest K0 b k).card * τ j) :=
        div_le_div_of_nonneg_right (by exact_mod_cast total) (mul_pos tk tj).le
    _ = _ := by
        have := tk.ne'; have := tj.ne'
        field_simp

end

/-! ## The choice -/

theorem choice_of_conditions {K0 : ℕ} {b τ y H : ℕ → ℕ} {μ : ℕ → ℕ → ℚ} (h0 : 0 < K0)
    (hB : Bridge K0) (hO : CondO K0 b) (hE : CondE K0 b τ) (hN : Numbers K0 b τ y H μ) :
    Choice := by
  intro n
  obtain ⟨c, hc1, hc2⟩ := hB
  let V : ℕ → Finset ℕ := fun k => if k < K0 then {c k} else rest K0 b k
  have Vb : ∀ k, V k ⊆ band k := by
    intro k
    simp only [V]
    split_ifs with h
    · intro x hx; rw [mem_singleton.mp hx]; exact hc1 k h
    · exact rest_sub k
  have Vne : ∀ k, (V k).Nonempty := by
    intro k
    simp only [V]
    split_ifs with h
    · exact singleton_nonempty _
    · have := hN.pos (grp k); have := hE k (by omega)
      exact card_pos.mp (by omega)
  let E : Finset ℕ → Finset ℕ → Finset (ℕ × ℕ) := fun A B =>
    (A ×ˢ B).filter fun p => p.1 ∣ p.2 ∨ p.2 ∣ p.1
  have mE : ∀ A B p, p ∈ E A B ↔ p ∈ A ×ˢ B ∧ (p.1 ∣ p.2 ∨ p.2 ∣ p.1) := fun A B p => mem_filter
  -- no conflict with a block below the start
  have low0 : ∀ i k, i < k → i < K0 → ∀ x ∈ V i, ∀ w ∈ V k, ¬ x ∣ w := by
    intro i k hik hi x hx w hw
    by_cases hk : k < K0
    · simp only [V, if_pos hi] at hx
      simp only [V, if_pos hk] at hw
      rw [mem_singleton.mp hx, mem_singleton.mp hw]
      exact hc2 i k hik hk
    · simp only [V, if_neg hk] at hw
      exact (mem_filter.mp hw).2 i hik (Or.inl hi) x (Vb i hx)
  have nodown : ∀ i k, i < k → ∀ x ∈ V i, ∀ w ∈ V k, ¬ w ∣ x := by
    intro i k hik x hx w hw d
    have h1 := band_lt i k hik x (Vb i hx) w (Vb k hw)
    exact absurd (Nat.le_of_dvd (coin_pos (Vb i hx)) d) (not_le.mpr h1)
  have E0 : ∀ i k, i ≠ k → (i < K0 ∨ k < K0) → E (V i) (V k) = ∅ := by
    intro i k ne hlow
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨x, w⟩ hp
    obtain ⟨h1, h2⟩ := (mE _ _ _).mp hp
    obtain ⟨hx, hw⟩ := mem_product.mp h1
    simp only at hx hw h2
    rcases lt_or_gt_of_ne ne with lt | lt
    · have : i < K0 := by omega
      rcases h2 with d | d
      · exact low0 i k lt this x hx w hw d
      · exact nodown i k lt x hx w hw d
    · have : k < K0 := by omega
      rcases h2 with d | d
      · exact nodown k i lt w hw x hx d
      · exact low0 k i lt this w hw x hx d
  have EL : ∀ i k, i < k → K0 ≤ i → (E (V i) (V k)).card = (pr K0 b i k).card := by
    intro i k hik hi
    have hVi : V i = rest K0 b i := by simp only [V, if_neg (not_lt.mpr hi)]
    have hVk : V k = rest K0 b k := by simp only [V, if_neg (not_lt.mpr (hi.trans hik.le))]
    congr 1
    ext ⟨x, w⟩
    rw [mE]
    unfold pr
    rw [mem_filter, hVi, hVk]
    refine and_congr_right fun hp => ⟨fun h => h.resolve_right fun d => ?_, Or.inl⟩
    obtain ⟨hx, hw⟩ := mem_product.mp hp
    exact nodown i k hik x (hVi ▸ hx) w (hVk ▸ hw) d
  have EU : ∀ i k, k < i → K0 ≤ k → (E (V i) (V k)).card = (pr K0 b k i).card := by
    intro i k hik hk
    rw [← EL k i hik hk]
    refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨x, w⟩ hp
      obtain ⟨h1, h2⟩ := (mE _ _ _).mp hp
      exact (mE _ _ _).mpr ⟨mem_product.mpr ⟨(mem_product.mp h1).2, (mem_product.mp h1).1⟩, h2.symm⟩
    · rintro ⟨x, w⟩ _ ⟨x', w'⟩ _ e
      simp only [Prod.mk.injEq] at e ⊢
      exact ⟨e.2, e.1⟩
    · rintro ⟨x, w⟩ hp
      obtain ⟨h1, h2⟩ := (mE _ _ _).mp hp
      exact ⟨(w, x), (mE _ _ _).mpr
        ⟨mem_product.mpr ⟨(mem_product.mp h1).2, (mem_product.mp h1).1⟩, h2.symm⟩, rfl⟩
  have key : ∀ k < n, ∑ i ∈ (range n).erase k,
      ((E (V i) (V k)).card : ℚ) / ((V i).card * (V k).card) ≤ 1 / 4 := by
    intro k hk
    by_cases hk0 : K0 ≤ k
    swap
    · have : ∑ i ∈ (range n).erase k, ((E (V i) (V k)).card : ℚ) / ((V i).card * (V k).card) = 0 := by
        refine sum_eq_zero fun i hi => ?_
        rw [E0 i k (ne_of_mem_erase hi) (Or.inr (by omega))]; simp
      rw [this]; norm_num
    have hVk : V k = rest K0 b k := by simp only [V, if_neg (not_lt.mpr hk0)]
    let f : ℕ → ℚ := fun i => ((E (V i) (V k)).card : ℚ) / ((V i).card * (V k).card)
    let Lo : Finset ℕ := (range n).filter fun i => i < k ∧ K0 ≤ i ∧ grp i < grp k
    let Up : Finset ℕ := (range n).filter fun i => k < i
    have fzero : ∀ i ∈ (range n).erase k, i ∉ Lo ∪ Up → f i = 0 := by
      intro i hi hni
      have ne := ne_of_mem_erase hi
      have hr := mem_of_mem_erase hi
      simp only [f]
      rcases lt_or_gt_of_ne ne with lt | lt
      · by_cases hi0 : K0 ≤ i
        · have hg : grp i = grp k := by
            have h1 : grp i ≤ grp k := Nat.log_mono_right lt.le
            by_contra hne
            exact hni (mem_union_left _ (mem_filter.mpr ⟨hr, lt, hi0, by omega⟩))
          have : pr K0 b i k = ∅ := by
            by_cases ht : Tiny K0 b i k
            · exact pr_empty_of_tiny lt ht
            · rw [eq_empty_iff_forall_notMem]
              rintro ⟨x, w⟩ hp
              obtain ⟨h1, h2⟩ := mem_filter.mp hp
              obtain ⟨hx, hw⟩ := mem_product.mp h1
              exact same_group hO hi0 lt hg ht (rest_sub _ hx) (rest_sub _ hw) h2
          rw [EL i k lt hi0, this]; simp
        · rw [E0 i k ne (Or.inl (by omega))]; simp
      · exact absurd (mem_union_right _ (mem_filter.mpr ⟨hr, lt⟩)) hni
    have sub : Lo ∪ Up ⊆ (range n).erase k := by
      intro i hi
      rcases mem_union.mp hi with h | h
      · obtain ⟨h1, h2, _⟩ := mem_filter.mp h
        exact mem_erase.mpr ⟨by omega, h1⟩
      · obtain ⟨h1, h2⟩ := mem_filter.mp h
        exact mem_erase.mpr ⟨by omega, h1⟩
    have dLU : Disjoint Lo Up := by
      rw [disjoint_left]
      intro i h1 h2
      have := (mem_filter.mp h1).2.1
      have := (mem_filter.mp h2).2
      omega
    have e1 : ∑ i ∈ (range n).erase k, f i = ∑ i ∈ Lo, f i + ∑ i ∈ Up, f i := by
      rw [← sum_union dLU]
      exact (sum_subset sub fzero).symm
    have hLo : ∑ i ∈ Lo, f i ≤
        ∑ j ∈ range (grp k), μ j (grp k) := by
      rw [← sum_fiberwise_of_maps_to (g := grp) (t := range (grp k))
        (fun i hi => mem_range.mpr (mem_filter.mp hi).2.2.2)]
      refine sum_le_sum fun j hj => ?_
      let G := Lo.filter fun i => grp i = j
      have hG : ∀ i ∈ G, K0 ≤ i ∧ i < k ∧ grp i = j := by
        intro i hi
        obtain ⟨h1, h2⟩ := mem_filter.mp hi
        obtain ⟨_, h3, h4, _⟩ := mem_filter.mp h1
        exact ⟨h4, h3, h2⟩
      have hf : ∑ i ∈ G, f i = ∑ i ∈ G, ((pr K0 b i k).card : ℚ) /
          ((rest K0 b i).card * (rest K0 b k).card) := by
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨h1, h2, _⟩ := hG i hi
        have hVi : V i = rest K0 b i := by simp only [V, if_neg (not_lt.mpr h1)]
        simp only [f]
        rw [EL i k h2 h1, hVi, hVk]
      change ∑ i ∈ G, f i ≤ _
      rw [hf]
      rcases hN.part j (grp k) (mem_range.mp hj) with ⟨R, hR, hm⟩ | hm
      · exact (low_bound1 hN hO hE hk0 hR G hG).trans hm
      · exact (low_bound2 hN hO hE (n := n) hk0 h0 G
          (fun i hi => (mem_filter.mp (mem_filter.mp hi).1).1) hG).trans hm
    have hUp : ∑ i ∈ Up, f i ≤ ∑ j ∈ Ico (grp k) (grp n + 1), 1 / (τ j : ℚ) := by
      rw [← sum_fiberwise_of_maps_to (g := grp) (t := Ico (grp k) (grp n + 1))
        (fun i hi => by
          obtain ⟨h1, h2⟩ := mem_filter.mp hi
          have a1 : grp k ≤ grp i := Nat.log_mono_right h2.le
          have a2 : grp i ≤ grp n := Nat.log_mono_right (mem_range.mp h1).le
          exact mem_Ico.mpr ⟨a1, by omega⟩)]
      refine sum_le_sum fun j _ => ?_
      let G := Up.filter fun i => grp i = j
      have hG : ∀ i ∈ G, k < i ∧ grp i = j := by
        intro i hi
        obtain ⟨h1, h2⟩ := mem_filter.mp hi
        exact ⟨(mem_filter.mp h1).2, h2⟩
      have hf : ∑ i ∈ G, f i = ∑ i ∈ G, ((pr K0 b k i).card : ℚ) /
          ((rest K0 b k).card * (rest K0 b i).card) := by
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨h2, _⟩ := hG i hi
        have hVi : V i = rest K0 b i := by simp only [V, if_neg (show ¬ i < K0 by omega)]
        simp only [f]
        rw [EU i k h2 hk0, hVi, hVk, mul_comm]
      change ∑ i ∈ G, f i ≤ _
      rw [hf]
      exact high_bound hN hO hE hk0 G hG
    change ∑ i ∈ (range n).erase k, f i ≤ 1 / 4
    rw [e1]
    exact (add_le_add hLo hUp).trans (hN.sum (grp k) (grp n + 1))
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
  obtain ⟨f, hf, hc⟩ := transversal_quarter (V := fun i : Fin n => V i)
    (R := fun u v => u ∣ v ∨ v ∣ u) mE (fun u v h => h.symm) (fun i => Vne i) fin
  refine ⟨fun i => if h : i < n then f ⟨i, h⟩ else 0, fun k hk => ?_, fun i k hik hk d => ?_⟩
  · simp only [dif_pos hk]; exact Vb k (hf ⟨k, hk⟩)
  · have hi : i < n := by omega
    simp only [dif_pos hk, dif_pos hi] at d
    exact hc ⟨i, hi⟩ ⟨k, hk⟩ (fun e => absurd (congrArg Fin.val e) (by simp only; omega)) (Or.inl d)

end A000041.E42
