import E44Mod
import E47Mod

namespace A000041.E48
open Finset Classical
open A000041.E39 (transversal_quarter u u_def u_le u_top)
open A000041.E47 (Upper Chain H2_of_chain)
open A000041.F0 (W0v w0_eq w0_lt_u)
open A000041.E42 (few_divisors)

/-! ## Golden-ratio blocks
Block 0 is the first weight w0 = p(8208)+2. Block k holds the weights in [Lb k, Lb (k+1)) that no core coin divides.
Lb (k+2) = Lb (k+1) + Lb k, so each block is about 1.618 times the one before, and the blocks are
complete by construction. Any index is permitted (not only 35m+19). -/

/-- The block boundaries for a general first weight `g`. -/
def Lg (g : ℕ) : ℕ → ℕ
  | 0 => g
  | 1 => g + 1
  | k + 2 => Lg g (k + 1) + Lg g k

theorem Lg_ge (g k : ℕ) : g ≤ Lg g k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => exact le_rfl
    | 1 => exact Nat.le_succ _
    | k + 2 => have := ih (k + 1) (by omega); show g ≤ Lg g (k + 1) + Lg g k; omega

theorem Lg_lt (g : ℕ) (hg : 0 < g) (k : ℕ) : Lg g k < Lg g (k + 1) := by
  rcases k with _ | k
  · show g < g + 1; omega
  · show Lg g (k + 1) < Lg g (k + 1) + Lg g k
    have := Lg_ge g k
    omega

theorem Lg_mono (g : ℕ) (hg : 0 < g) {i k : ℕ} (h : i ≤ k) : Lg g i ≤ Lg g k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (Lg_lt g hg k).le

theorem Lg_sum (g k : ℕ) (hk : 1 ≤ k) : Lg g (k + 1) = g + 1 + ∑ j ∈ range k, Lg g j := by
  induction k, hk using Nat.le_induction with
  | base => show g + 1 + g = g + 1 + ∑ j ∈ range 1, Lg g j; simp [Lg]
  | succ k hk ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    show Lg g (k + 1) + Lg g k = Lg g (k + 1) + Lg g k
    rfl

theorem g_pos : 0 < W0v := by
  rw [← w0_eq]; exact Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_left 2 _)

/-- The block boundaries. -/
noncomputable def Lb (k : ℕ) : ℕ := Lg (W0v) k

theorem Lb_pos (k : ℕ) : W0v ≤ Lb k := Lg_ge _ k
theorem Lb_mono {i k : ℕ} (h : i ≤ k) : Lb i ≤ Lb k := Lg_mono _ g_pos h
theorem Lb_sum (k : ℕ) (hk : 1 ≤ k) : Lb (k + 1) = W0v + 1 + ∑ j ∈ range k, Lb j := Lg_sum _ k hk
theorem Lg_one (g : ℕ) : Lg g 1 = g + 1 := rfl
theorem Lb_one : Lb 1 = W0v + 1 := Lg_one _

/-- The blocks. -/
noncomputable def band (k : ℕ) : Finset ℕ :=
  (Ico (Lb k) (Lb (k + 1))).filter fun v =>
    (∃ m : ℕ, 0 < m ∧ v = OMA.S_oeis_a000041.a m + 2) ∧ ∀ x ∈ A000041.CoreP.Z, ¬ x ∣ v

theorem mem_band {k v : ℕ} : v ∈ band k ↔ Lb k ≤ v ∧ v < Lb (k + 1) ∧ Upper v := by
  unfold band
  rw [mem_filter, mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, h3, h4, (Lb_pos k).trans h1⟩
  · rintro ⟨h1, h2, h3, h4, _⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩

theorem band_lt (i k : ℕ) (h : i < k) : ∀ x ∈ band i, ∀ y ∈ band k, x < y := by
  intro x hx y hy
  have := (mem_band.mp hx).2.1
  have := (mem_band.mp hy).1
  have := Lb_mono (show i + 1 ≤ k by omega)
  omega

/-- The choice of one weight from each block without a dividing pair. -/
def Choice : Prop := ∀ n, ∃ v : ℕ → ℕ, (∀ k < n, v k ∈ band k) ∧
  ∀ i k, i < k → k < n → ¬ v i ∣ v k

theorem chain_of_choice (h : Choice) : Chain := by
  intro t
  obtain ⟨v, hv, hd⟩ := h (t + 1)
  have hu : ∀ k < t + 1, Upper (v k) := fun k hk => (mem_band.mp (hv k hk)).2.2
  have pos : ∀ k < t + 1, 1 ≤ v k := by
    intro k hk
    have := (hu k hk).2.2
    have := g_pos
    omega
  have wl := w0_lt_u
  refine ⟨t + 1, v, hu, fun k hk => ?_, fun i hi j hj ne => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have := (mem_band.mp (hv 0 hk)).2.1
      rw [Lb_one] at this
      simp only [range_zero, sum_empty, add_zero]
      omega
    · have h1 := (mem_band.mp (hv k hk)).2.1
      rw [Lb_sum k hk1] at h1
      have h2 : ∑ j ∈ range k, Lb j ≤ ∑ j ∈ range k, v j :=
        sum_le_sum fun j hj => (mem_band.mp (hv j (by have := mem_range.mp hj; omega))).1
      omega
  · rcases lt_or_gt_of_ne ne with lt | lt
    · exact hd i j lt hj
    · intro d
      have := Nat.le_of_dvd (pos j hj) d
      have := band_lt j i lt _ (hv j hj) _ (hv i hi)
      omega
  · have : ∑ i ∈ range (t + 1), 1 ≤ ∑ i ∈ range (t + 1), v i :=
      sum_le_sum fun i hi => pos i (mem_range.mp hi)
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at this
    omega


/-! ## The conditions -/

/-- Size group of a block. -/
def grp (k : ℕ) : ℕ := Nat.log 2 k

/-- Block `i` is tiny for block `k`: it has a coin at most the gcd bound of `k`. -/
def Tiny (b : ℕ → ℕ) (i k : ℕ) : Prop := ∃ d ∈ band i, d ≤ 2 ^ b (grp k)

/-- Coins of block `k` that no chosen Bridge coin divides, and no coin of a tiny block from `K0` on. -/
noncomputable def rest (c : ℕ → ℕ) (K0 : ℕ) (b : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (band k).filter fun v => (∀ i < K0, ¬ c i ∣ v) ∧
    ∀ i < k, K0 ≤ i → Tiny b i k → ∀ x ∈ band i, ¬ x ∣ v

/-- Condition O: two different coins of one size group have a gcd of at most `2^b`. -/
def CondO (K0 : ℕ) (b : ℕ → ℕ) : Prop := ∀ k k', K0 ≤ k → K0 ≤ k' → grp k = grp k' →
  ∀ w ∈ band k, ∀ w' ∈ band k', w ≠ w' → Nat.gcd w w' ≤ 2 ^ b (grp k)

/-- A choice for the blocks below the start. -/
def IsBridge (c : ℕ → ℕ) (K0 : ℕ) : Prop := (∀ k < K0, c k ∈ band k) ∧
  ∀ i k, i < k → k < K0 → ¬ c i ∣ c k

/-- (Not used here, kept from E43.) E-start: in the blocks from `K0` to `K1`, the chosen Bridge coins divide at most `A k` coins. -/
def EStart (c : ℕ → ℕ) (K0 K1 : ℕ) (A : ℕ → ℕ) : Prop := ∀ k, K0 ≤ k → k < K1 →
  ((band k).filter fun v => ∃ i < K0, c i ∣ v).card ≤ A k

/-- E-tiny: tiny numbers divide at most `B k` coins. Tiny are the chosen Bridge coins at most the gcd
bound, and the coins of tiny blocks from `K0` on. -/
def ETiny (c : ℕ → ℕ) (K0 : ℕ) (b B : ℕ → ℕ) : Prop := ∀ k, K0 ≤ k →
  ((band k).filter fun v => (∃ i < K0, c i ≤ 2 ^ b (grp k) ∧ c i ∣ v) ∨
    ∃ i < k, K0 ≤ i ∧ Tiny b i k ∧ ∃ x ∈ band i, x ∣ v).card ≤ B k

/-- Sizes of the blocks. After `K1` the Bridge coins that are not tiny cost at most `K0`. -/
def Size (K0 K1 : ℕ) (A B τ : ℕ → ℕ) : Prop :=
  (∀ k, K0 ≤ k → k < K1 → A k + B k + τ (grp k) ≤ (band k).card) ∧
  ∀ k, K0 ≤ k → K1 ≤ k → K0 + B k + τ (grp k) ≤ (band k).card

/-- After deletion at least `τ` coins are left (derived below). -/
def Big (c : ℕ → ℕ) (K0 : ℕ) (b τ : ℕ → ℕ) : Prop := ∀ k, K0 ≤ k → τ (grp k) ≤ (rest c K0 b k).card

/-- Numbers only, needed from group `g1` on. -/
structure Numbers' (K0 g1 : ℕ) (b τ y H : ℕ → ℕ) (μ : ℕ → ℕ → ℚ) : Prop where
  pos : ∀ j, 0 < τ j
  low : ∀ k, K0 ≤ k → ∀ x ∈ band k, 2 ^ y (grp k) ≤ x
  high : ∀ k, K0 ≤ k → ∀ x ∈ band k, x < 2 ^ H (grp k)
  part : ∀ j g, j < g → g1 ≤ g → (∃ R : ℕ, H g + b j * ((R + 1) * R / 2) ≤ y j * (R + 1) ∧
    (R : ℚ) / τ j ≤ μ j g) ∨ (2 ^ j : ℚ) / τ g ≤ μ j g
  sum : ∀ g G, g1 ≤ g → ∑ j ∈ range g, μ j g + ∑ j ∈ Ico g G, 1 / (τ j : ℚ) ≤ 1 / 4
  tail : ∀ G, ∑ j ∈ Ico g1 G, 1 / (τ j : ℚ) ≤ 1 / 8

/-- Seed: a FINITE condition on the blocks from `K0` to `K1`: the density of dividing pairs at each
block is at most 1/8. It replaces E-start. -/
noncomputable def Seed (c : ℕ → ℕ) (K0 K1 : ℕ) (b : ℕ → ℕ) : Prop := ∀ k, K0 ≤ k → k < K1 →
  ∑ i ∈ (Ico K0 K1).erase k,
    ((((rest c K0 b i) ×ˢ (rest c K0 b k)).filter fun p => p.1 ∣ p.2 ∨ p.2 ∣ p.1).card : ℚ) /
      ((rest c K0 b i).card * (rest c K0 b k).card) ≤ 1 / 8

/-- Sizes: in the seed blocks at least `τ` coins are left (finite), after `K1` the block holds
`K0 + B + τ` coins. -/
def Size' (c : ℕ → ℕ) (K0 K1 : ℕ) (b B τ : ℕ → ℕ) : Prop :=
  (∀ k, K0 ≤ k → k < K1 → τ (grp k) ≤ (rest c K0 b k).card) ∧
  ∀ k, K0 ≤ k → K1 ≤ k → K0 + B k + τ (grp k) ≤ (band k).card

section
variable {c : ℕ → ℕ} {K0 : ℕ} {b τ y H : ℕ → ℕ} {μ : ℕ → ℕ → ℚ} {g1 : ℕ}

theorem rest_sub (k : ℕ) : rest c K0 b k ⊆ band k := by unfold rest; exact filter_subset _ _

theorem coin_pos {k x : ℕ} (hx : x ∈ band k) : 0 < x := by
  have := (mem_band.mp hx).2.2.2.2
  have := g_pos
  omega

/-- A coin of a block that is not tiny divides at most one coin of a size group. -/
theorem one_multiple (hO : CondO K0 b) {i k k' : ℕ} (hk : K0 ≤ k) (hk' : K0 ≤ k')
    (hg : grp k = grp k') (ht : ¬ Tiny b i k) {x w w' : ℕ} (hx : x ∈ band i)
    (hw : w ∈ band k) (hw' : w' ∈ band k') (h1 : x ∣ w) (h2 : x ∣ w') : w = w' := by
  by_contra ne
  have h3 := hO k k' hk hk' hg w hw w' hw' ne
  have h4 := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (coin_pos hw)) (Nat.dvd_gcd h1 h2)
  exact ht ⟨x, hx, h4.trans h3⟩

/-- Coins of the same size group do not divide each other, if the lower block is not tiny. -/
theorem same_group (hO : CondO K0 b) {i k : ℕ} (hi : K0 ≤ i) (hik : i < k)
    (hg : grp i = grp k) (ht : ¬ Tiny b i k) {x w : ℕ} (hx : x ∈ band i) (hw : w ∈ band k) :
    ¬ x ∣ w := by
  intro d
  have ne : x ≠ w := ne_of_lt (band_lt i k hik x hx w hw)
  have h3 := hO i k hi (hi.trans hik.le) hg x hx w hw ne
  rw [Nat.gcd_eq_left d, hg] at h3
  exact ht ⟨x, hx, h3⟩

/-- Number of pairs `x ∣ w` with `x` in block `i` and `w` in block `k`. -/
noncomputable def pr (c : ℕ → ℕ) (K0 : ℕ) (b : ℕ → ℕ) (i k : ℕ) : Finset (ℕ × ℕ) :=
  (rest c K0 b i ×ˢ rest c K0 b k).filter fun p => p.1 ∣ p.2

theorem pr_empty_of_tiny {i k : ℕ} (hi : K0 ≤ i) (hik : i < k) (ht : Tiny b i k) : pr c K0 b i k = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨x, w⟩ hp
  obtain ⟨h1, h2⟩ := mem_filter.mp hp
  obtain ⟨hx, hw⟩ := mem_product.mp h1
  exact (mem_filter.mp hw).2.2 i hik hi ht x (rest_sub _ hx) h2

theorem blocks_in_group (j n : ℕ) : ((range n).filter fun i => grp i = j ∧ 0 < i).card ≤ 2 ^ j := by
  have sub : ((range n).filter fun i => grp i = j ∧ 0 < i) ⊆ Ico (2 ^ j) (2 ^ (j + 1)) := by
    intro i hi
    obtain ⟨_, hg, h0⟩ := mem_filter.mp hi
    unfold grp at hg
    rw [← hg]
    exact mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) i⟩
  refine (card_le_card sub).trans ?_
  rw [Nat.card_Ico, pow_succ]; omega

theorem disj {i k : ℕ} (h : i ≠ k) : Disjoint (rest c K0 b i) (rest c K0 b k) := by
  rw [disjoint_left]
  intro x hx hx'
  rcases lt_or_gt_of_ne h with lt | lt
  · exact lt_irrefl x (band_lt i k lt x (rest_sub _ hx) x (rest_sub _ hx'))
  · exact lt_irrefl x (band_lt k i lt x (rest_sub _ hx') x (rest_sub _ hx))

theorem size_pos (hN : Numbers' K0 g1 b τ y H μ) (hE : Big c K0 b τ) {k : ℕ} (hk : K0 ≤ k) :
    (0 : ℚ) < (rest c K0 b k).card := by
  have := hN.pos (grp k); have := hE k hk
  exact_mod_cast (by omega : 0 < (rest c K0 b k).card)

/-- Lower blocks of one group, first bound: few divisors. -/
theorem low_bound1 (hN : Numbers' K0 g1 b τ y H μ) (hO : CondO K0 b) (hE : Big c K0 b τ)
    {j k R : ℕ} (hk : K0 ≤ k) (hR : H (grp k) + b j * ((R + 1) * R / 2) ≤ y j * (R + 1))
    (G : Finset ℕ) (hG : ∀ i ∈ G, K0 ≤ i ∧ i < k ∧ grp i = j) :
    ∑ i ∈ G, ((pr c K0 b i k).card : ℚ) / ((rest c K0 b i).card * (rest c K0 b k).card) ≤
      (R : ℚ) / τ j := by
  have tk := size_pos hN hE hk
  have tj : (0 : ℚ) < τ j := by exact_mod_cast hN.pos j
  have total : ∑ i ∈ G, (pr c K0 b i k).card ≤ (rest c K0 b k).card * R := by
    have e : ∀ i ∈ G, (pr c K0 b i k).card =
        ∑ w ∈ rest c K0 b k, ((rest c K0 b i).filter fun x => x ∣ w).card := by
      intro i _
      unfold pr
      rw [card_filter, sum_product_right]
      exact sum_congr rfl fun w _ => (card_filter _ _).symm
    rw [sum_congr rfl e, sum_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun w hw => ?_
    have hwb := rest_sub _ hw
    have hd : (G : Set ℕ).PairwiseDisjoint fun i => (rest c K0 b i).filter fun x => x ∣ w := by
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
  calc _ ≤ ∑ i ∈ G, ((pr c K0 b i k).card : ℚ) / (τ j * (rest c K0 b k).card) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨h1, _, h3⟩ := hG i hi
        have hs : (τ j : ℚ) ≤ (rest c K0 b i).card := by
          have := hE i h1; rw [h3] at this; exact_mod_cast this
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos tj tk)
          (mul_le_mul_of_nonneg_right hs tk.le)
    _ = ((∑ i ∈ G, (pr c K0 b i k).card : ℕ) : ℚ) / (τ j * (rest c K0 b k).card) := by
        rw [← sum_div]; push_cast; rfl
    _ ≤ (((rest c K0 b k).card * R : ℕ) : ℚ) / (τ j * (rest c K0 b k).card) :=
        div_le_div_of_nonneg_right (by exact_mod_cast total) (mul_pos tj tk).le
    _ = _ := by
        push_cast
        have := tk.ne'; have := tj.ne'
        field_simp

/-- Lower blocks of one group, second bound: each coin has at most one multiple in block `k`. -/
theorem low_bound2 (hN : Numbers' K0 g1 b τ y H μ) (hO : CondO K0 b) (hE : Big c K0 b τ)
    {j k n : ℕ} (hk : K0 ≤ k) (h0 : 0 < K0) (G : Finset ℕ) (hn : G ⊆ range n)
    (hG : ∀ i ∈ G, K0 ≤ i ∧ i < k ∧ grp i = j) :
    ∑ i ∈ G, ((pr c K0 b i k).card : ℚ) / ((rest c K0 b i).card * (rest c K0 b k).card) ≤
      (2 ^ j : ℚ) / τ (grp k) := by
  have tk := size_pos hN hE hk
  have tg : (0 : ℚ) < τ (grp k) := by exact_mod_cast hN.pos (grp k)
  have each : ∀ i ∈ G, ((pr c K0 b i k).card : ℚ) / ((rest c K0 b i).card * (rest c K0 b k).card) ≤
      1 / τ (grp k) := by
    intro i hi
    obtain ⟨h1, h2, _⟩ := hG i hi
    have ti := size_pos hN hE h1
    have hc : (pr c K0 b i k).card ≤ (rest c K0 b i).card := by
      by_cases ht : Tiny b i k
      · rw [pr_empty_of_tiny h1 h2 ht]; simp
      · refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq e => ?_)
        · exact (mem_product.mp (mem_filter.mp hp).1).1
        · obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
          obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
          obtain ⟨a1, a2⟩ := mem_product.mp hp1
          obtain ⟨b1, b2⟩ := mem_product.mp hq1
          refine Prod.ext e ?_
          rw [← e] at hq2
          exact one_multiple hO hk hk rfl ht (rest_sub _ a1) (rest_sub _ a2) (rest_sub _ b2) hp2 hq2
    have hs : (τ (grp k) : ℚ) ≤ (rest c K0 b k).card := by exact_mod_cast hE k hk
    rw [div_le_div_iff₀ (mul_pos ti tk) tg]
    have hc' : ((pr c K0 b i k).card : ℚ) ≤ (rest c K0 b i).card := by exact_mod_cast hc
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
theorem high_bound (hN : Numbers' K0 g1 b τ y H μ) (hO : CondO K0 b) (hE : Big c K0 b τ)
    {j k : ℕ} (hk : K0 ≤ k) (G : Finset ℕ) (hG : ∀ i ∈ G, k < i ∧ grp i = j) :
    ∑ i ∈ G, ((pr c K0 b k i).card : ℚ) / ((rest c K0 b k).card * (rest c K0 b i).card) ≤
      (1 : ℚ) / τ j := by
  have tk := size_pos hN hE hk
  have tj : (0 : ℚ) < τ j := by exact_mod_cast hN.pos j
  have total : ∑ i ∈ G, (pr c K0 b k i).card ≤ (rest c K0 b k).card := by
    have e : ∀ i ∈ G, (pr c K0 b k i).card =
        ∑ x ∈ rest c K0 b k, ((rest c K0 b i).filter fun w => x ∣ w).card := by
      intro i _
      unfold pr
      rw [card_filter, sum_product]
      exact sum_congr rfl fun w _ => (card_filter _ _).symm
    rw [sum_congr rfl e, sum_comm, card_eq_sum_ones]
    refine sum_le_sum fun x hx => ?_
    have hd : (G : Set ℕ).PairwiseDisjoint fun i => (rest c K0 b i).filter fun w => x ∣ w := by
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
    by_cases ht : Tiny b k i
    · exact absurd a2 ((mem_filter.mp a1).2.2 k g1 hk ht x (rest_sub _ hx))
    · exact one_multiple hO (by omega) (by omega) (g2.trans g2'.symm) ht (rest_sub _ hx)
        (rest_sub _ a1) (rest_sub _ b1) a2 b2
  calc _ ≤ ∑ i ∈ G, ((pr c K0 b k i).card : ℚ) / ((rest c K0 b k).card * τ j) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨h1, h3⟩ := hG i hi
        have hs : (τ j : ℚ) ≤ (rest c K0 b i).card := by
          have := hE i (by omega); rw [h3] at this; exact_mod_cast this
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos tk tj)
          (mul_le_mul_of_nonneg_left hs tk.le)
    _ = ((∑ i ∈ G, (pr c K0 b k i).card : ℕ) : ℚ) / ((rest c K0 b k).card * τ j) := by
        rw [← sum_div]; push_cast; rfl
    _ ≤ ((rest c K0 b k).card : ℚ) / ((rest c K0 b k).card * τ j) :=
        div_le_div_of_nonneg_right (by exact_mod_cast total) (mul_pos tk tj).le
    _ = _ := by
        have := tk.ne'; have := tj.ne'
        field_simp

end

/-! ## E-start and E-tiny give the sizes -/

/-- After deletion the blocks are large enough. The part of E-start after `K1` is proved here. -/
theorem big_of_parts {c : ℕ → ℕ} {K0 K1 : ℕ} {b τ B : ℕ → ℕ} (hO : CondO K0 b)
    (hT : ETiny c K0 b B) (hZ : Size' c K0 K1 b B τ) : Big c K0 b τ := by
  intro k hk
  let X := (band k).filter fun v => ∃ i < K0, c i ∣ v
  let Y := (band k).filter fun v => (∃ i < K0, c i ≤ 2 ^ b (grp k) ∧ c i ∣ v) ∨
    ∃ i < k, K0 ≤ i ∧ Tiny b i k ∧ ∃ x ∈ band i, x ∣ v
  have hY : Y.card ≤ B k := hT k hk
  have cover : ∀ U : Finset ℕ, X ⊆ U ∪ Y → (band k).card ≤ (rest c K0 b k).card + (U.card + Y.card) := by
    intro U hU
    have sub : band k ⊆ rest c K0 b k ∪ (U ∪ Y) := by
      intro v hv
      by_cases h1 : ∃ i < K0, c i ∣ v
      · exact mem_union_right _ (hU (mem_filter.mpr ⟨hv, h1⟩))
      · by_cases h2 : ∃ i < k, K0 ≤ i ∧ Tiny b i k ∧ ∃ x ∈ band i, x ∣ v
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hv, Or.inr h2⟩))
        · push Not at h1 h2
          exact mem_union_left _ (mem_filter.mpr ⟨hv, h1, h2⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  by_cases hk1 : k < K1
  · exact hZ.1 k hk hk1
  · -- each Bridge coin that is not tiny divides at most one coin of the block
    let W := (range K0).filter fun i => ¬ c i ≤ 2 ^ b (grp k)
    let U := W.biUnion fun i => (band k).filter fun v => c i ∣ v
    have hU : U.card ≤ K0 := by
      refine (card_biUnion_le).trans ?_
      calc ∑ i ∈ W, ((band k).filter fun v => c i ∣ v).card ≤ ∑ _i ∈ W, 1 := by
            refine sum_le_sum fun i hi => ?_
            have hbig := (mem_filter.mp hi).2
            rw [card_le_one]
            intro w hw w' hw'
            obtain ⟨a1, a2⟩ := mem_filter.mp hw
            obtain ⟨b1, b2⟩ := mem_filter.mp hw'
            by_contra ne
            have h3 := hO k k hk hk rfl w a1 w' b1 ne
            have h4 := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (coin_pos a1)) (Nat.dvd_gcd a2 b2)
            exact hbig (h4.trans h3)
        _ = W.card := by simp
        _ ≤ K0 := (card_filter_le _ _).trans (by simp)
    have hX : X ⊆ U ∪ Y := by
      intro v hv
      obtain ⟨h1, i, hi, d⟩ := mem_filter.mp hv
      by_cases ht : c i ≤ 2 ^ b (grp k)
      · exact mem_union_right _ (mem_filter.mpr ⟨h1, Or.inl ⟨i, hi, ht, d⟩⟩)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, ht⟩,
          mem_filter.mpr ⟨h1, d⟩⟩)
    have := cover U hX
    have := hZ.2 k hk (by omega)
    omega

/-- E-tiny is empty while no coin is as small as the gcd bound. -/
theorem etiny_empty {c : ℕ → ℕ} {K0 : ℕ} {b : ℕ → ℕ} {k : ℕ} (hc : ∀ i < K0, c i ∈ band i)
    (h : 2 ^ b (grp k) < W0v) :
    ((band k).filter fun v => (∃ i < K0, c i ≤ 2 ^ b (grp k) ∧ c i ∣ v) ∨
      ∃ i < k, K0 ≤ i ∧ Tiny b i k ∧ ∃ x ∈ band i, x ∣ v).card = 0 := by
  have low : ∀ i, ∀ x ∈ band i, W0v ≤ x := by
    intro i x hx
    exact (mem_band.mp hx).2.2.2.2
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro v hv
  rcases (mem_filter.mp hv).2 with ⟨i, hi, hle, _⟩ | ⟨i, _, _, ⟨d, hd, hle⟩, _⟩
  · have := low i _ (hc i hi); omega
  · have := low i d hd; omega

/-! ## The choice -/

theorem choice_of_seed {c : ℕ → ℕ} {K0 g1 : ℕ} {b τ y H : ℕ → ℕ} {μ : ℕ → ℕ → ℚ} (h0 : 0 < K0)
    (hB : IsBridge c K0) (hO : CondO K0 b) (hE : Big c K0 b τ) (hN : Numbers' K0 g1 b τ y H μ)
    (hD : Seed c K0 (2 ^ g1) b) (hK : K0 ≤ 2 ^ g1) : Choice := by
  intro n
  obtain ⟨hc1, hc2⟩ := hB
  let V : ℕ → Finset ℕ := fun k => if k < K0 then {c k} else rest c K0 b k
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
      simp only [V, if_pos hi] at hx
      rw [mem_singleton.mp hx]
      exact (mem_filter.mp hw).2.1 i hi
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
  have EL : ∀ i k, i < k → K0 ≤ i → (E (V i) (V k)).card = (pr c K0 b i k).card := by
    intro i k hik hi
    have hVi : V i = rest c K0 b i := by simp only [V, if_neg (not_lt.mpr hi)]
    have hVk : V k = rest c K0 b k := by simp only [V, if_neg (not_lt.mpr (hi.trans hik.le))]
    congr 1
    ext ⟨x, w⟩
    rw [mE]
    unfold pr
    rw [mem_filter, hVi, hVk]
    refine and_congr_right fun hp => ⟨fun h => h.resolve_right fun d => ?_, Or.inl⟩
    obtain ⟨hx, hw⟩ := mem_product.mp hp
    exact nodown i k hik x (hVi ▸ hx) w (hVk ▸ hw) d
  have EU : ∀ i k, k < i → K0 ≤ k → (E (V i) (V k)).card = (pr c K0 b k i).card := by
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
    have hVk : V k = rest c K0 b k := by simp only [V, if_neg (not_lt.mpr hk0)]
    by_cases hk1 : k < 2 ^ g1
    · -- below the LLL start: the seed density, and the one-multiple bound above it
      let f : ℕ → ℚ := fun i => ((E (V i) (V k)).card : ℚ) / ((V i).card * (V k).card)
      let Mi : Finset ℕ := (Ico K0 (2 ^ g1)).erase k
      let Up : Finset ℕ := (range n).filter fun i => 2 ^ g1 ≤ i
      have f0 : ∀ i, 0 ≤ f i := fun i => div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have e1 : ∑ i ∈ (range n).erase k, f i ≤ ∑ i ∈ Mi, f i + ∑ i ∈ Up, f i := by
        have dMU : Disjoint Mi Up := by
          rw [disjoint_left]
          intro i h1 h2
          have := (mem_Ico.mp (mem_of_mem_erase h1)).2
          have := (mem_filter.mp h2).2
          omega
        rw [← sum_union dMU]
        have hz : ∑ i ∈ (range n).erase k, f i = ∑ i ∈ ((range n).erase k).filter (fun i => K0 ≤ i), f i := by
          symm
          apply sum_subset (filter_subset _ _)
          intro i hi hni
          have : i < K0 := by
            by_contra hc
            exact hni (mem_filter.mpr ⟨hi, by omega⟩)
          simp only [f]
          rw [E0 i k (ne_of_mem_erase hi) (Or.inl this)]; simp
        rw [hz]
        refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => f0 i
        obtain ⟨h1, h2⟩ := mem_filter.mp hi
        have ne := ne_of_mem_erase h1
        have hr := mem_of_mem_erase h1
        by_cases hig : i < 2 ^ g1
        · exact mem_union_left _ (mem_erase.mpr ⟨ne, mem_Ico.mpr ⟨h2, hig⟩⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hr, by omega⟩)
      have hMi : ∑ i ∈ Mi, f i ≤ 1 / 8 := by
        refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) (hD k hk0 hk1)
        have hi0 := (mem_Ico.mp (mem_of_mem_erase hi)).1
        have hVi : V i = rest c K0 b i := by simp only [V, if_neg (not_lt.mpr hi0)]
        simp only [f]
        rw [hVi, hVk]
      have hUp : ∑ i ∈ Up, f i ≤ ∑ j ∈ Ico g1 (grp n + g1 + 1), 1 / (τ j : ℚ) := by
        rw [← sum_fiberwise_of_maps_to (g := grp) (t := Ico g1 (grp n + g1 + 1))
          (fun i hi => by
            obtain ⟨h1, h2⟩ := mem_filter.mp hi
            have a1 : g1 ≤ grp i := by
              have := Nat.log_mono_right (b := 2) h2
              rwa [Nat.log_pow (by norm_num)] at this
            have a2 : grp i ≤ grp n := Nat.log_mono_right (mem_range.mp h1).le
            exact mem_Ico.mpr ⟨a1, by omega⟩)]
        refine sum_le_sum fun j _ => ?_
        let G := Up.filter fun i => grp i = j
        have hG : ∀ i ∈ G, k < i ∧ grp i = j := by
          intro i hi
          obtain ⟨h1, h2⟩ := mem_filter.mp hi
          have := (mem_filter.mp h1).2
          exact ⟨by omega, h2⟩
        have hf : ∑ i ∈ G, f i = ∑ i ∈ G, ((pr c K0 b k i).card : ℚ) /
            ((rest c K0 b k).card * (rest c K0 b i).card) := by
          refine sum_congr rfl fun i hi => ?_
          obtain ⟨h2, _⟩ := hG i hi
          have hVi : V i = rest c K0 b i := by simp only [V, if_neg (show ¬ i < K0 by omega)]
          simp only [f]
          rw [EU i k h2 hk0, hVi, hVk, mul_comm]
        change ∑ i ∈ G, f i ≤ _
        rw [hf]
        exact high_bound hN hO hE hk0 G hG
      have ht := hN.tail (grp n + g1 + 1)
      change ∑ i ∈ (range n).erase k, f i ≤ 1 / 4
      linarith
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
          have : pr c K0 b i k = ∅ := by
            by_cases ht : Tiny b i k
            · exact pr_empty_of_tiny hi0 lt ht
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
    have hg1k : g1 ≤ grp k := by
      have := Nat.log_mono_right (b := 2) (not_lt.mp hk1)
      rwa [Nat.log_pow (by norm_num)] at this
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
      have hf : ∑ i ∈ G, f i = ∑ i ∈ G, ((pr c K0 b i k).card : ℚ) /
          ((rest c K0 b i).card * (rest c K0 b k).card) := by
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨h1, h2, _⟩ := hG i hi
        have hVi : V i = rest c K0 b i := by simp only [V, if_neg (not_lt.mpr h1)]
        simp only [f]
        rw [EL i k h2 h1, hVi, hVk]
      change ∑ i ∈ G, f i ≤ _
      rw [hf]
      rcases hN.part j (grp k) (mem_range.mp hj) hg1k with ⟨R, hR, hm⟩ | hm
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
      have hf : ∑ i ∈ G, f i = ∑ i ∈ G, ((pr c K0 b k i).card : ℚ) /
          ((rest c K0 b k).card * (rest c K0 b i).card) := by
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨h2, _⟩ := hG i hi
        have hVi : V i = rest c K0 b i := by simp only [V, if_neg (show ¬ i < K0 by omega)]
        simp only [f]
        rw [EU i k h2 hk0, hVi, hVk, mul_comm]
      change ∑ i ∈ G, f i ≤ _
      rw [hf]
      exact high_bound hN hO hE hk0 G hG
    change ∑ i ∈ (range n).erase k, f i ≤ 1 / 4
    rw [e1]
    have hg : g1 ≤ grp k := by
      have := Nat.log_mono_right (b := 2) (not_lt.mp hk1)
      rwa [Nat.log_pow (by norm_num)] at this
    exact (add_le_add hLo hUp).trans (hN.sum (grp k) (grp n + 1) hg)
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

/-- No E-start: the Bridge ends at `K0`, the seed condition is finite, and the rest follows from
`CondO`, `ETiny` and numbers. -/
theorem choice_of_parts {c : ℕ → ℕ} {K0 g1 : ℕ} {b τ y H B : ℕ → ℕ} {μ : ℕ → ℕ → ℚ}
    (h0 : 0 < K0) (hK : K0 ≤ 2 ^ g1) (hB : IsBridge c K0) (hO : CondO K0 b)
    (hT : ETiny c K0 b B) (hZ : Size' c K0 (2 ^ g1) b B τ) (hD : Seed c K0 (2 ^ g1) b)
    (hN : Numbers' K0 g1 b τ y H μ) : Choice :=
  choice_of_seed h0 hB hO (big_of_parts hO hT hZ) hN hD hK

theorem H2_of_seed (fin : OMA.R_oeis_a000041_R1_H2_R2.H1) {c : ℕ → ℕ} {K0 g1 : ℕ}
    {b τ y H B : ℕ → ℕ} {μ : ℕ → ℕ → ℚ}
    (h0 : 0 < K0) (hK : K0 ≤ 2 ^ g1) (hB : IsBridge c K0) (hO : CondO K0 b)
    (hT : ETiny c K0 b B) (hZ : Size' c K0 (2 ^ g1) b B τ) (hD : Seed c K0 (2 ^ g1) b)
    (hN : Numbers' K0 g1 b τ y H μ) : OMA.R_oeis_a000041_R1.H2 :=
  H2_of_chain fin (chain_of_choice (choice_of_parts h0 hK hB hO hT hZ hD hN))

end A000041.E48
