import FormalConjectures.ErdosProblems.«142»

/-!
# Uniform growth of the finite Roth number above the golden ratio

`R = rothNumberNat` (equal to `Erdos142.r 3`). Results:

* `roth_growth_13_8`: `9896 R(8n) ≤ 9895 R(13n)` (exact 63-term certificate);
* `OMA.FibGrowth.roth_fib_growth`: for every `k` and every `J` with
  `24 F(2k+2) k (4J+1)^k ≤ 2^J`,
  `(N+1) R(F(2k+2) n) ≤ N R(F(2k+3) n)` with `N = 12 F(2k+2) (4J+1)^k + 1`;
* `OMA.FibGrowth.roth_growth_above_golden`: for every real `λ > φ` there is
  `ε > 0` with `(1+ε) R(n) ≤ R(⌊λ n⌋)` for all large `n`;
* `OMA.Erdos142Lib.r_three_growth_above_golden` and `r_three_growth_13_8`: the
  same for the upstream `Erdos142.r 3` (via `r_three_eq_rothNumberNat`);
* `OMA.FibGrowth.roth_growth_below_golden`: for every real `λ > F(462)/F(461)`
  (strictly below `φ`), `∃ ε > 0`, `(1+ε) R(n) ≤ R(⌊λ n⌋)` for all large `n`;
  `OMA.Erdos142Lib.r_three_growth_below_golden`: some `λ < φ` works for `r 3`;
* `OMA.FibGrowth.roth_growth_below_golden_117` and
  `OMA.Erdos142Lib.r_three_growth_below_golden_117`: the same for every
  `λ > F(118)/F(117)` (below `φ` by about `3·10⁻⁴⁹`), using an explicit seed:
  the radix-71 sphere layer `SeedCount.sphere_seed : 2^58 + 1 ≤ R((71^13+1)/2)`,
  whose size 387740249305636864 is computed by the kernel (`SeedCount.card_sphere`).
  Below `φ` the descent chain is closed by a seed: the no-carry product
  `R(m) R(n) ≤ R((2m-1) n)` and Mathlib's Behrend bound `R(2^317) ≥ 2^230 + 1`.

The golden ratio is the sharp threshold for arguments that only use splitting,
gluing and monotonicity (@eilamc14, LeftToSolve note on GoldenRatioThreshold).
The interpolation lemmas are from @eilamc14 (note 160694) and the gluing lemma
from @Deldor14 (note 152710), recompiled unchanged. New here: `grid_growth`,
the plateau-descent induction (`descent`, `chain`, `fib_growth`) and the
transfer to all real dilations above φ.
-/

set_option autoImplicit false

namespace Erdos142GridInterpolation

/-- Multiply the value of the straight-line interpolant at `x / m` by `m`. -/
def linear (f : ℕ → ℤ) (m x : ℕ) : ℤ :=
  ((m : ℤ) - (x % m : ℕ)) * f (x / m) + (x % m : ℕ) * f (x / m + 1)

/-- Couple the two interpolation steps with minimum overlap of their upper
endpoints. The resulting sum of the indices lies on the two adjacent grid
points of the sum. -/
theorem linear_add_le (f g h : ℕ → ℤ) (m x y : ℕ) (hm : 0 < m)
    (hpair : ∀ e j : ℕ, e ≤ 1 → j ≤ 1 →
      h (x / m + y / m + e + j) ≤ f (x / m + e) + g (y / m + j)) :
    linear h m (x + y) ≤ linear f m x + linear g m y := by
  let a := x / m
  let b := y / m
  let r := x % m
  let s := y % m
  have hr : r < m := Nat.mod_lt _ hm
  have hs : s < m := Nat.mod_lt _ hm
  have hsplit : x + y = m * (a + b) + (r + s) := by
    have hx := Nat.div_add_mod x m
    have hy := Nat.div_add_mod y m
    change m * a + r = x at hx
    change m * b + s = y at hy
    rw [Nat.mul_add]
    omega
  have hdiv : (x + y) / m = a + b + (r + s) / m := by
    rw [hsplit, Nat.mul_add_div hm]
  have hmod : (x + y) % m = (r + s) % m := by
    rw [hsplit, Nat.mul_add_mod]
  have h00 : h (a+b) ≤ f a + g b := by simpa [a,b] using hpair 0 0 (by decide) (by decide)
  have h10 : h (a+b+1) ≤ f (a+1) + g b := by simpa [a,b] using hpair 1 0 (by decide) (by decide)
  have h01 : h (a+b+1) ≤ f a + g (b+1) := by simpa [a,b] using hpair 0 1 (by decide) (by decide)
  have h11 : h (a+b+1+1) ≤ f (a+1) + g (b+1) := hpair 1 1 (by decide) (by decide)
  unfold linear
  rw [hdiv, hmod]
  change ((m : ℤ) - ((r+s)%m : ℕ)) * h (a+b+(r+s)/m) +
      (((r+s)%m : ℕ) : ℤ) * h (a+b+(r+s)/m+1) ≤
    ((m : ℤ) - r) * f a + (r : ℤ) * f (a+1) +
      (((m : ℤ) - s) * g b + (s : ℤ) * g (b+1))
  by_cases hrc : r+s < m
  · rw [Nat.div_eq_of_lt hrc, Nat.mod_eq_of_lt hrc, Nat.add_zero]
    push_cast
    have hw : 0 ≤ (m : ℤ) - r - s := by omega
    have w0 := mul_le_mul_of_nonneg_left h00 hw
    have w1 := mul_le_mul_of_nonneg_left h10 (Nat.cast_nonneg r : (0 : ℤ) ≤ r)
    have w2 := mul_le_mul_of_nonneg_left h01 (Nat.cast_nonneg s : (0 : ℤ) ≤ s)
    nlinarith only [w0, w1, w2]
  · have hrepr : r+s = m*1 + (r+s-m) := by omega
    have hrem : r+s-m < m := by omega
    have hq : (r+s)/m = 1 := by rw [hrepr, Nat.mul_add_div hm, Nat.div_eq_of_lt hrem]
    have hrem' : (r+s)%m = r+s-m := by
      calc
        (r+s)%m = (m*1+(r+s-m))%m := congrArg (· % m) hrepr
        _ = _ := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    rw [hq, hrem', Nat.cast_sub (by omega : m ≤ r+s)]
    push_cast
    have hw10 : 0 ≤ (m : ℤ) - s := by omega
    have hw01 : 0 ≤ (m : ℤ) - r := by omega
    have hw11 : 0 ≤ (r : ℤ) + s - m := by omega
    have w0 := mul_le_mul_of_nonneg_left h10 hw10
    have w1 := mul_le_mul_of_nonneg_left h01 hw01
    have w2 := mul_le_mul_of_nonneg_left h11 hw11
    nlinarith only [w0, w1, w2]

/-- Straight-line interpolation preserves monotonicity. -/
theorem linear_mono (f : ℕ → ℤ) (hf : Monotone f) (m : ℕ) (hm : 0 < m) :
    Monotone (linear f m) := by
  intro x y hxy
  have hx : (((x % m : ℕ) : ℤ)) ≤ m := by exact_mod_cast (Nat.mod_lt x hm).le
  have hy : (((y % m : ℕ) : ℤ)) ≤ m := by exact_mod_cast (Nat.mod_lt y hm).le
  have hq := Nat.div_le_div_right (c := m) hxy
  obtain heq | hlt := hq.eq_or_lt
  · have hrem : x % m ≤ y % m := by
      have hx' := Nat.div_add_mod x m
      have hy' := Nat.div_add_mod y m
      rw [heq] at hx'
      omega
    have hmul := mul_nonneg
      (show 0 ≤ (((y % m : ℕ) : ℤ)) - (((x % m : ℕ) : ℤ)) by exact sub_nonneg.mpr (by exact_mod_cast hrem))
      (sub_nonneg.mpr (hf (show y/m ≤ y/m+1 by omega)))
    unfold linear
    rw [heq]
    nlinarith only [hmul]
  · have h₁ := mul_le_mul_of_nonneg_left (hf (show x/m ≤ x/m+1 by omega)) (sub_nonneg.mpr hx)
    have h₂ := mul_le_mul_of_nonneg_left (hf (show y/m ≤ y/m+1 by omega))
      (Nat.cast_nonneg (y % m) : (0 : ℤ) ≤ y % m)
    have h₃ := mul_le_mul_of_nonneg_left (hf (show x/m+1 ≤ y/m by omega))
      (Nat.cast_nonneg m : (0 : ℤ) ≤ m)
    unfold linear
    nlinarith only [h₁, h₂, h₃]

/-- The numerator of the interpolated Roth number. -/
def interp (m x : ℕ) : ℕ :=
  (m - x % m) * rothNumberNat (x/m) + (x % m) * rothNumberNat (x/m+1)

theorem linear_roth (m x : ℕ) (hm : 0 < m) :
    linear (fun a => (rothNumberNat a : ℤ)) m x = (interp m x : ℤ) := by
  simp [linear, interp, Nat.cast_sub (Nat.mod_lt x hm).le]

theorem interp_subadd (m x y : ℕ) (hm : 0 < m) :
    interp m (x+y) ≤ interp m x + interp m y := by
  let f := fun a => (rothNumberNat a : ℤ)
  have H := linear_add_le f f f m x y hm (by
    intro e j _ _
    dsimp [f]
    rw [show x/m+y/m+e+j = (x/m+e)+(y/m+j) by omega]
    exact_mod_cast rothNumberNat_add_le (x/m+e) (y/m+j))
  dsimp [f] at H
  rw [linear_roth m (x+y) hm, linear_roth m x hm, linear_roth m y hm] at H
  exact_mod_cast H

theorem interp_mono (m : ℕ) (hm : 0 < m) : Monotone (interp m) := by
  intro x y hxy
  let f := fun a => (rothNumberNat a : ℤ)
  have H := linear_mono f (by
    intro a b hab
    change (rothNumberNat a : ℤ) ≤ (rothNumberNat b : ℤ)
    exact_mod_cast rothNumberNat.monotone hab) m hm hxy
  dsimp [f] at H
  rw [linear_roth m x hm, linear_roth m y hm] at H
  exact_mod_cast H

end Erdos142GridInterpolation

open Finset

namespace Erdos142DoublingGrowth

/-- Separate two arbitrary optimal sets by the shortest universal gap between
    two intervals of these lengths. Coordinates in the first interval start at zero. This lemma and its Lean proof
    are from @Deldor14’s Erdős #142 Roth-growth development. -/
private theorem glue (a b n : ℕ) (hb : 0 < b) (hba : b ≤ a) (hn : 2*a+b ≤ n+1) :
    rothNumberNat a + rothNumberNat b ≤ rothNumberNat n := by
  obtain ⟨A,hA,ca,fa⟩ := rothNumberNat_spec a
  obtain ⟨B,hB,cb,fb⟩ := rothNumberNat_spec b
  let s := 2*a-1
  let lift : ℕ → ℕ := fun x => s+x
  let U := A ∪ B.image lift
  have boundA {x} (h : x ∈ A) : x < a := mem_range.mp (hA h)
  have boundB {x} (h : x ∈ B) : x < b := mem_range.mp (hB h)
  have hs : s+1=2*a := by dsimp [s]; omega
  have separate : Disjoint A (B.image lift) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hy
    have := boundA hx
    dsimp [lift] at *
    omega
  have free : ThreeAPFree (↑U : Set ℕ) := by
    apply threeAPFree_iff_eq_right.mpr
    intro x hx y hy z hz eq
    have tag {v} (h : v ∈ U) : v ∈ A ∨ ∃ t ∈ B, v=s+t := by
      rcases mem_union.mp h with h|h
      · exact Or.inl h
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        exact Or.inr ⟨t,ht,rfl⟩
    rcases tag hx with x0|⟨u,hu,rfl⟩ <;>
      rcases tag hy with y0|⟨v,hv,rfl⟩ <;>
      rcases tag hz with z0|⟨w,hw,rfl⟩
    all_goals try exact threeAPFree_iff_eq_right.mp fa x0 y0 z0 eq
    all_goals try
      have mid : u+w=v+v := by omega
      have uw := threeAPFree_iff_eq_right.mp fb hu hv hw mid
      omega
    all_goals
      first | have bx := boundA x0 | have bx := boundB hu
      first | have by' := boundA y0 | have by' := boundB hv
      first | have bz := boundA z0 | have bz := boundB hw
      omega
  apply free.le_rothNumberNat
  · intro x hx
    rcases mem_union.mp hx with h|h
    · have := boundA h; omega
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      have := boundB hy
      dsimp [lift]; omega
  · dsimp [U]
    rw [card_union_of_disjoint separate, card_image_of_injective _ (show Function.Injective lift by
      intro x y h; dsimp [lift] at h; omega), ca, cb]


open Erdos142GridInterpolation

private theorem shifted_pair (q j e f : ℕ) (hj : j ≤ q) (he : e ≤ 1) (hf : f ≤ 1) :
    rothNumberNat (q+e) + rothNumberNat (j+f) ≤ rothNumberNat (q+j+e+f+q) := by
  by_cases ha : q + e = 0
  · rw [ha, rothNumberNat_zero, zero_add]
    apply rothNumberNat.monotone
    omega
  by_cases hb : j + f = 0
  · rw [hb, rothNumberNat_zero, add_zero]
    apply rothNumberNat.monotone
    omega
  by_cases hab : j + f ≤ q + e
  · apply glue _ _ _ (by omega) hab (by omega)
  · rw [add_comm]
    apply glue _ _ _ (by omega) (by omega) (by omega)

/-- The one-site saving in the integer separation bound absorbs the rounding
of the longer interval. Thus splitting and gluing both survive interpolation. -/
theorem interp_glue (m x y : ℕ) (hm : 0 < m) (hy : y ≤ x) :
    interp m x + interp m y ≤ interp m (2*x+y) := by
  let R := fun n => (rothNumberNat n : ℤ)
  let q := x / m
  have hq : y/m ≤ q := Nat.div_le_div_right hy
  have H := linear_add_le (fun n => -R n) (fun n => -R n) (fun n => -R (n+q))
    m x y hm (by
      intro e j he hj
      have h := shifted_pair q (y/m) e j hq he hj
      dsimp [R, q] at *
      omega)
  have shift : linear R m (x+y+q*m) =
      linear (fun n => R (n+q)) m (x+y) := by
    unfold linear
    rw [Nat.add_mul_div_right (x+y) q hm, Nat.add_mul_mod_self_right (x+y) q m]
    rw [show (x+y)/m+q+1=(x+y)/m+1+q by omega]
  have neg (g : ℕ → ℤ) (z : ℕ) :
      linear (fun n => -g n) m z = -linear g m z := by unfold linear; ring
  rw [neg (fun n => R (n+q)), neg R, neg R, ← shift] at H
  dsimp [R] at H
  rw [linear_roth _ _ hm, linear_roth _ _ hm, linear_roth _ _ hm] at H
  have first : interp m x + interp m y ≤ interp m (x+y+q*m) := by omega
  apply first.trans (interp_mono m hm ?_)
  have hr : q*m ≤ x := Nat.div_mul_le_self _ _
  omega

/-- Any certificate built from splitting, gluing and monotonicity on the grid
`F i = interp M (i*n)` transfers to the Roth number itself. -/
theorem grid_growth (M P Q c d : ℕ) (hM : 0 < M)
    (hcert : ∀ F : ℕ → ℤ, (∀ a b, F (a + b) ≤ F a + F b) →
      (∀ a b, b ≤ a → F a + F b ≤ F (2 * a + b)) →
      (∀ a b, a ≤ b → F a ≤ F b) → (c : ℤ) * F (Q*M) ≤ d * F (P*M))
    (n : ℕ) : c * rothNumberNat (Q*n) ≤ d * rothNumberNat (P*n) := by
  let F := fun i : ℕ => (interp M (i*n) : ℤ)
  have S (a b : ℕ) : F (a+b) ≤ F a + F b := by
    dsimp [F]
    rw [Nat.add_mul]
    exact_mod_cast interp_subadd M (a*n) (b*n) hM
  have G (a b : ℕ) (h : b ≤ a) : F a + F b ≤ F (2*a+b) := by
    dsimp [F]
    rw [Nat.add_mul, Nat.mul_assoc]
    exact_mod_cast interp_glue M (a*n) (b*n) hM (Nat.mul_le_mul_right n h)
  have Mo (a b : ℕ) (h : a ≤ b) : F a ≤ F b := by
    dsimp [F]
    exact_mod_cast interp_mono M hM (Nat.mul_le_mul_right n h)
  have h := hcert F S G Mo
  have exactGrid (k : ℕ) : interp M (M*k) = M * rothNumberNat k := by
    simp only [interp, Nat.mul_mod_right, Nat.sub_zero, Nat.mul_div_cancel_left k hM,
      Nat.zero_mul, Nat.add_zero]
  change (c : ℤ) * (interp M (Q*M*n) : ℤ) ≤ d * (interp M (P*M*n) : ℤ) at h
  rw [show Q*M*n = M*(Q*n) by ring, show P*M*n = M*(P*n) by ring, exactGrid, exactGrid] at h
  push_cast at h
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have : (M : ℤ) * (c * rothNumberNat (Q*n)) ≤ M * (d * rothNumberNat (P*n)) := by linarith
  exact_mod_cast le_of_mul_le_mul_left this hM'

set_option maxHeartbeats 4000000 in
/-- Exact positive combination of splitting, gluing and monotonicity
inequalities on a grid; all intermediate grid values cancel. -/
theorem cert_13_8 (F : ℕ → ℤ)
    (sub : ∀ a b, F (a + b) ≤ F a + F b)
    (glue : ∀ a b, b ≤ a → F a + F b ≤ F (2 * a + b))
    (mono : ∀ a b, a ≤ b → F a ≤ F b) :
    9896 * F 320 ≤ 9895 * F 520 := by
  linear_combination
    8 * (glue 12 6 (by decide)) +
    8 * (glue 12 7 (by decide)) +
    32 * (sub 25 19) +
    16 * (glue 25 25 (by decide)) +
    8 * (glue 27 22 (by decide)) +
    32 * (glue 29 19 (by decide)) +
    8 * (glue 30 17 (by decide)) +
    16 * (sub 31 13) +
    32 * (glue 31 15 (by decide)) +
    16 * (sub 32 12) +
    16 * (glue 32 13 (by decide)) +
    16 * (sub 66 55) +
    114 * (glue 66 65 (by decide)) +
    212 * (sub 70 51) +
    212 * (glue 70 57 (by decide)) +
    16 * (glue 72 55 (by decide)) +
    212 * (glue 74 51 (by decide)) +
    16 * (glue 75 49 (by decide)) +
    212 * (glue 76 47 (by decide)) +
    8 * (sub 77 27) +
    204 * (glue 77 45 (by decide)) +
    987 * (sub 168 152) +
    987 * (sub 176 144) +
    987 * (glue 176 168 (by decide)) +
    987 * (sub 184 136) +
    987 * (glue 184 152 (by decide)) +
    987 * (sub 188 132) +
    987 * (glue 188 144 (by decide)) +
    987 * (sub 192 128) +
    987 * (glue 192 136 (by decide)) +
    987 * (sub 194 126) +
    987 * (glue 194 132 (by decide)) +
    987 * (sub 196 124) +
    987 * (glue 196 128 (by decide)) +
    98 * (sub 197 57) +
    563 * (sub 197 123) +
    987 * (glue 197 126 (by decide)) +
    114 * (sub 198 57) +
    1436 * (sub 198 122) +
    563 * (glue 198 123 (by decide)) +
    987 * (glue 198 124 (by decide)) +
    8 * (sub 199 6) +
    8 * (sub 199 17) +
    4 * (sub 199 22) +
    32 * (sub 199 29) +
    64 * (sub 199 44) +
    16 * (sub 199 72) +
    212 * (sub 199 74) +
    204 * (sub 199 76) +
    228 * (sub 199 121) +
    1436 * (glue 199 122 (by decide)) +
    8 * (sub 205 7) +
    8 * (sub 212 31) +
    8 * (sub 216 104) +
    4 * (sub 221 22) +
    32 * (sub 228 15) +
    108 * (sub 243 77) +
    98 * (sub 254 66) +
    114 * (sub 255 65) +
    16 * (sub 271 49) +
    212 * (sub 273 47) +
    204 * (sub 275 45) +
    563 * (mono 519 520 (by decide))

/-- Uniform growth at dilation 13/8 for the largest three-term
progression-free subset of an integer interval, valid for every n. -/
theorem roth_growth_13_8 (n : ℕ) :
    9896 * rothNumberNat (8*n) ≤ 9895 * rothNumberNat (13*n) := by
  have := grid_growth 40 13 8 9896 9895 (by decide)
    (fun F S G Mo => by exact_mod_cast cert_13_8 F S G Mo) n
  exact this

end Erdos142DoublingGrowth
namespace OMA.FibGrowth

/-- Splitting, gluing and monotonicity: the three inequalities satisfied by
the grid interpolant of the Roth number. -/
structure SGM (F : ℕ → ℤ) : Prop where
  sub : ∀ a b, F (a + b) ≤ F a + F b
  glue : ∀ a b, b ≤ a → F a + F b ≤ F (2 * a + b)
  mono : ∀ a b, a ≤ b → F a ≤ F b

variable {F : ℕ → ℤ}

theorem SGM.scale (hF : SGM F) (c : ℕ) : SGM (fun i => F (c * i)) where
  sub a b := by simpa [Nat.mul_add] using hF.sub (c * a) (c * b)
  glue a b h := by
    have := hF.glue (c * a) (c * b) (Nat.mul_le_mul_left c h)
    simpa [Nat.mul_add, Nat.mul_left_comm] using this
  mono a b h := hF.mono _ _ (Nat.mul_le_mul_left c h)

theorem SGM.nonneg (hF : SGM F) (i : ℕ) : 0 ≤ F i := by
  have h0 := hF.sub 0 0
  have h1 := hF.mono 0 i (Nat.zero_le i)
  simp at h0
  linarith

/-- One halving step of the plateau descent. -/
theorem step (hF : SGM F) (x w e : ℕ) (h : w + 3 * e ≤ x) :
    F (x - e) ≤ F (x - 2 * e) + (F (2 * x + w) - F (x + w)) := by
  have h1 := hF.sub (x - 2 * e) (w + 2 * e)
  have h2 := hF.glue (x - e) (w + 2 * e) (by omega)
  rw [show x - 2 * e + (w + 2 * e) = x + w by omega] at h1
  rw [show 2 * (x - e) + (w + 2 * e) = 2 * x + w by omega] at h2
  linarith

theorem halving (hF : SGM F) (x w d K : ℕ) (hx : w + d * 2 ^ (K + 1) = x) :
    ∀ j, j ≤ K → F (x - d * 2 ^ (K - j)) ≤
      F (x - d * 2 ^ K) + j * (F (2 * x + w) - F (x + w)) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have ih := ih (by omega)
    have hp : 2 ^ (K - j) = 2 * 2 ^ (K - (j + 1)) := by
      rw [← pow_succ']; congr 1; omega
    have hle : 3 * 2 ^ (K - (j + 1)) ≤ 2 ^ (K + 1) := by
      have : 2 ^ (K - (j + 1)) * 4 ≤ 2 ^ (K + 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hs := step hF x w (d * 2 ^ (K - (j + 1))) (by
      have := Nat.mul_le_mul_left d hle
      rw [← hx]; nlinarith)
    rw [hp] at ih
    rw [show d * (2 * 2 ^ (K - (j + 1))) = 2 * (d * 2 ^ (K - (j + 1))) by ring] at ih
    push_cast
    linarith

theorem decay (hF : SGM F) (d : ℕ) : ∀ J, 2 ^ J * F d ≤ F (3 ^ J * d) := by
  intro J
  induction J with
  | zero => simp
  | succ J ih =>
    have := hF.glue (3 ^ J * d) (3 ^ J * d) le_rfl
    rw [show 2 * (3 ^ J * d) + 3 ^ J * d = 3 ^ (J + 1) * d by ring] at this
    rw [pow_succ]
    linarith

/-- Plateau descent: an almost flat interval `[x+w, 2x+w]` forces an almost
flat interval `[w, x]`, with an explicit loss. -/
theorem descent (hF : SGM F) (x w d J : ℕ) (hx : w + d * 2 ^ (2 * J + 1) = x) :
    2 ^ J * (F x - F w) ≤
      2 ^ J * (4 * J + 1) * (F (2 * x + w) - F (x + w)) + 2 * F (2 * x + w) := by
  set E := F (2 * x + w) - F (x + w)
  have hpow : 2 ^ (2 * J + 1) = 2 * 2 ^ (2 * J) := by rw [pow_succ]; ring
  have hx' : x = w + 2 * (d * 2 ^ (2 * J)) := by rw [← hx, hpow]; ring
  have hQ : d ≤ d * 2 ^ (2 * J) := Nat.le_mul_of_pos_right d (by positivity)
  -- base point t0 = w + d 2^(2J), the midpoint of [w, x]
  have hbase : 2 * F (x - d * 2 ^ (2 * J)) ≤ F (2 * x + w) := by
    have := hF.glue (x - d * 2 ^ (2 * J)) (x - d * 2 ^ (2 * J)) le_rfl
    have hm := hF.mono (2 * (x - d * 2 ^ (2 * J)) + (x - d * 2 ^ (2 * J))) (2 * x + w)
      (by omega)
    linarith
  have hh := halving hF x w d (2 * J) hx (2 * J) le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at hh
  have hd1 := hF.sub (x - d) d
  rw [show x - d + d = x by omega] at hd1
  have hd2 := hF.sub (x - d) (w + d)
  rw [show x - d + (w + d) = x + w by omega] at hd2
  have hd3 := hF.sub w d
  have hdec := decay hF d J
  have h34 : 3 ^ J * d ≤ 2 * x + w := by
    have : 3 ^ J ≤ 2 ^ (2 * J) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) J
    calc 3 ^ J * d = d * 3 ^ J := Nat.mul_comm _ _
      _ ≤ d * 2 ^ (2 * J) := Nat.mul_le_mul_left d this
      _ ≤ 2 * x + w := by omega
  have hm := hF.mono _ _ h34
  have key : F x - F w ≤ (4 * J + 1) * E + 2 * F d := by
    push_cast at hh
    linarith
  have h2J : (0 : ℤ) ≤ 2 ^ J := by positivity
  have := mul_le_mul_of_nonneg_left key h2J
  nlinarith

/-- Base gain on doubling (four inequalities). -/
theorem doubling (hF : SGM F) : 7 * F 4 ≤ 6 * F 8 := by
  have h1 := hF.glue 1 1 le_rfl
  have h2 := hF.sub 2 2
  have h3 := hF.sub 3 1
  have h4 := hF.glue 3 2 (by decide)
  norm_num at h1 h2 h3 h4
  linarith

theorem sub_iter (hF : SGM F) (u : ℕ) : ∀ n, 1 ≤ n → F (n * u) ≤ n * F u := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have := hF.sub (n * u) u
      rw [show n * u + u = (n + 1) * u by ring] at this
      have := ih h
      push_cast
      linarith

/-- Plateau error of the level-`j` Fibonacci interval `[F(2j+2) u, F(2j+3) u]`. -/
def D (F : ℕ → ℤ) (u j : ℕ) : ℤ := F (Nat.fib (2 * j + 3) * u) - F (Nat.fib (2 * j + 2) * u)

theorem level (hF : SGM F) (J c j : ℕ) :
    2 ^ J * D F (2 ^ (2 * J + 1) * c) j ≤
      2 ^ J * (4 * J + 1) * D F (2 ^ (2 * J + 1) * c) (j + 1) +
        2 * F (Nat.fib (2 * j + 5) * (2 ^ (2 * J + 1) * c)) := by
  set u := 2 ^ (2 * J + 1) * c
  have f4 : Nat.fib (2 * j + 4) = Nat.fib (2 * j + 2) + Nat.fib (2 * j + 3) := Nat.fib_add_two
  have f5 : Nat.fib (2 * j + 5) = Nat.fib (2 * j + 3) + Nat.fib (2 * j + 4) := Nat.fib_add_two
  have f3 : Nat.fib (2 * j + 3) = Nat.fib (2 * j + 1) + Nat.fib (2 * j + 2) := Nat.fib_add_two
  have h := descent hF (Nat.fib (2 * j + 3) * u) (Nat.fib (2 * j + 2) * u)
    (Nat.fib (2 * j + 1) * c) J (by rw [f3]; dsimp [u]; ring)
  have e1 : 2 * (Nat.fib (2 * j + 3) * u) + Nat.fib (2 * j + 2) * u = Nat.fib (2 * j + 5) * u := by
    rw [f5, f4]; ring
  have e2 : Nat.fib (2 * j + 3) * u + Nat.fib (2 * j + 2) * u = Nat.fib (2 * j + 4) * u := by
    rw [f4]; ring
  rw [e1, e2] at h
  unfold D
  rw [show 2 * (j + 1) + 3 = 2 * j + 5 by ring, show 2 * (j + 1) + 2 = 2 * j + 4 by ring]
  exact h

theorem chain (hF : SGM F) (J c : ℕ) : ∀ m : ℕ,
    2 ^ J * D F (2 ^ (2 * J + 1) * c) 0 ≤
      2 ^ J * (4 * J + 1) ^ m * D F (2 ^ (2 * J + 1) * c) m +
        2 * m * (4 * J + 1) ^ m * F (Nat.fib (2 * m + 3) * (2 ^ (2 * J + 1) * c)) := by
  set u := 2 ^ (2 * J + 1) * c
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hl := level hF J c m
    set B : ℤ := 4 * J + 1
    have hB : 1 ≤ B := by dsimp [B]; omega
    have hBm : (1 : ℤ) ≤ B ^ m := one_le_pow₀ hB
    have hBm' : B ^ m ≤ B ^ (m + 1) := by
      rw [pow_succ]; nlinarith
    set X := F (Nat.fib (2 * m + 3) * u)
    set Y := F (Nat.fib (2 * m + 5) * u)
    have hXY : X ≤ Y := hF.mono _ _ (Nat.mul_le_mul_right _ (Nat.fib_mono (by omega)))
    have hX : 0 ≤ X := hF.nonneg _
    rw [show 2 * (m + 1) + 3 = 2 * m + 5 by ring]
    have k1 := mul_le_mul_of_nonneg_left hl (show (0 : ℤ) ≤ B ^ m by positivity)
    have k2 : (m : ℤ) * (B ^ m * X) ≤ (m : ℤ) * (B ^ (m + 1) * Y) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hBm' hXY hX (by positivity)
    have k3 : B ^ m * Y ≤ B ^ (m + 1) * Y := mul_le_mul_of_nonneg_right hBm' (by linarith)
    have e : B ^ (m + 1) = B ^ m * B := pow_succ B m
    push_cast
    rw [e] at k2 k3 ⊢
    nlinarith

/-- Uniform growth at the Fibonacci dilation `F(2k+3)/F(2k+2)` for every
function with splitting, gluing and monotonicity, at the grid `u = 2^(2J+3)`. -/
theorem fib_growth (hF : SGM F) (k J : ℕ)
    (hJ : 24 * Nat.fib (2 * k + 2) * k * (4 * J + 1) ^ k ≤ 2 ^ J) :
    (12 * Nat.fib (2 * k + 2) * (4 * J + 1) ^ k + 2 : ℤ) * F (Nat.fib (2 * k + 2) * 2 ^ (2 * J + 3)) ≤
      (12 * Nat.fib (2 * k + 2) * (4 * J + 1) ^ k + 1) * F (Nat.fib (2 * k + 3) * 2 ^ (2 * J + 3)) := by
  have hu : 2 ^ (2 * J + 3) = 2 ^ (2 * J + 1) * 4 := by ring
  rw [hu]
  set u := 2 ^ (2 * J + 1) * 4
  have hc := chain hF J 4 k
  -- bottom: F u <= 6 D_0
  have hd := doubling (hF.scale (2 ^ (2 * J + 1)))
  have hD0 : D F u 0 = F (2 * u) - F u := by
    unfold D; norm_num [Nat.fib_two, Nat.fib_add_two]
  rw [show 2 ^ (2 * J + 1) * 8 = 2 * u by dsimp [u]; ring] at hd
  -- top
  set f := Nat.fib (2 * k + 2)
  have hf1 : 1 ≤ f := Nat.fib_pos.mpr (by omega)
  have hW := sub_iter hF u f hf1
  set W := F (f * u)
  set X := F (Nat.fib (2 * k + 3) * u)
  have hDk : D F u k = X - W := rfl
  rw [hDk] at hc
  rw [hD0] at hc
  have hWX : W ≤ X := hF.mono _ _ (Nat.mul_le_mul_right _ (Nat.fib_mono (by omega)))
  have hW0 : 0 ≤ W := hF.nonneg _
  set B : ℤ := 4 * J + 1
  set T : ℤ := 2 ^ J
  have hBk : (1 : ℤ) ≤ B ^ k := one_le_pow₀ (by dsimp [B]; omega)
  have hJ' : 24 * (f : ℤ) * k * B ^ k ≤ T := by dsimp [B, T]; exact_mod_cast hJ
  have hfz : (1 : ℤ) ≤ f := by exact_mod_cast hf1
  -- W <= 6 f D0
  have hW6 : T * W ≤ 6 * f * (T * (F (2 * u) - F u)) := by
    have : W ≤ 6 * f * (F (2 * u) - F u) := by
      have : (f : ℤ) * F u ≤ f * (6 * (F (2 * u) - F u)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left this (show (0 : ℤ) ≤ T by positivity)
    linarith
  have hc' := mul_le_mul_of_nonneg_left hc (show (0 : ℤ) ≤ 6 * f by positivity)
  -- 12 f k B^k <= T/2
  have g1 : 2 * (12 * f * k * B ^ k * W) ≤ T * W := by
    have := mul_le_mul_of_nonneg_right hJ' hW0; nlinarith
  have g2 : 2 * (12 * f * k * B ^ k * (X - W)) ≤ T * (X - W) := by
    have := mul_le_mul_of_nonneg_right hJ' (show (0 : ℤ) ≤ X - W by linarith); nlinarith
  have hT : (0 : ℤ) < T := by positivity
  have main : T * W ≤ T * ((12 * f * B ^ k + 1) * (X - W)) := by nlinarith
  have := le_of_mul_le_mul_left main hT
  nlinarith

end OMA.FibGrowth

/- ## Transfer to the Roth number -/

open OMA.FibGrowth in
theorem OMA.FibGrowth.exists_J (k : ℕ) :
    ∃ J, 24 * Nat.fib (2 * k + 2) * k * (4 * J + 1) ^ k ≤ 2 ^ J := by
  set C : ℝ := 24 * Nat.fib (2 * k + 2) * k * 5 ^ k + 1
  have hC : 0 < C := by positivity
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / C by positivity))
  obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.mp ht
  refine ⟨max J0 1, ?_⟩
  set J := max J0 1
  have hJ1 : 1 ≤ J := le_max_right _ _
  have h := hJ0 J (le_max_left _ _)
  have h2 : (0 : ℝ) < 2 ^ J := by positivity
  rw [div_lt_div_iff₀ h2 hC, one_mul] at h
  have h5 : ((4 * J + 1 : ℕ) : ℝ) ^ k ≤ 5 ^ k * (J : ℝ) ^ k := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    push_cast; linarith
  have : ((24 * Nat.fib (2 * k + 2) * k * (4 * J + 1) ^ k : ℕ) : ℝ) ≤ 2 ^ J := by
    push_cast
    have hk : (0 : ℝ) ≤ 24 * Nat.fib (2 * k + 2) * k := by positivity
    have := mul_le_mul_of_nonneg_left h5 hk
    push_cast at this
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ J by positivity) k]
  exact_mod_cast this

open OMA.FibGrowth Erdos142DoublingGrowth in
/-- Uniform growth of the Roth number at every Fibonacci dilation
`F(2k+3)/F(2k+2)` (which decrease to the golden ratio), for every `n`. -/
theorem OMA.FibGrowth.roth_fib_growth (k J : ℕ)
    (hJ : 24 * Nat.fib (2 * k + 2) * k * (4 * J + 1) ^ k ≤ 2 ^ J) (n : ℕ) :
    (12 * Nat.fib (2 * k + 2) * (4 * J + 1) ^ k + 2) * rothNumberNat (Nat.fib (2 * k + 2) * n) ≤
      (12 * Nat.fib (2 * k + 2) * (4 * J + 1) ^ k + 1) * rothNumberNat (Nat.fib (2 * k + 3) * n) := by
  apply grid_growth (2 ^ (2 * J + 3)) _ _ _ _ (by positivity)
  intro F S G Mo
  have := fib_growth ⟨S, G, Mo⟩ k J hJ
  push_cast
  exact this

open OMA.FibGrowth in
/-- Uniform growth of the Roth number at every dilation above the golden ratio:
for every real `λ > φ` there is `ε > 0` with `(1+ε) R(n) ≤ R(⌊λ n⌋)` for all
large `n`. -/
theorem OMA.FibGrowth.roth_growth_above_golden (l : ℝ) (hl : Real.goldenRatio < l) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (1 + ε) * (rothNumberNat n : ℝ) ≤ rothNumberNat ⌊l * n⌋₊ := by
  -- a Fibonacci ratio between φ and l
  have hψ2 : 0 < Real.goldenConj ^ 2 := by nlinarith [Real.goldenConj_neg]
  have hψ2' : Real.goldenConj ^ 2 < 1 := by
    have h1 := Real.goldenConj_neg; have h2 := Real.neg_one_lt_goldenConj; nlinarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hl) hψ2'
  set Q := Nat.fib (2 * k + 2)
  set P := Nat.fib (2 * k + 3)
  have hQ1 : 1 ≤ Q := Nat.fib_pos.mpr (by omega)
  have hQ : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have hbin := Real.fib_succ_sub_goldenRatio_mul_fib (2 * k + 2)
  have hPQ : (P : ℝ) < l * Q := by
    have e : Real.goldenConj ^ (2 * k + 2) = (Real.goldenConj ^ 2) ^ k * Real.goldenConj ^ 2 := by
      rw [pow_add, pow_mul]
    have : Real.goldenConj ^ (2 * k + 2) < l - Real.goldenRatio := by
      rw [e]; nlinarith [pow_pos hψ2 k]
    have hφQ : Real.goldenRatio ≤ Real.goldenRatio * Q := by nlinarith [Real.goldenRatio_pos]
    change (P : ℝ) - Real.goldenRatio * Q = _ at hbin
    nlinarith
  obtain ⟨J, hJ⟩ := exists_J k
  set N := 12 * Q * (4 * J + 1) ^ k + 1
  refine ⟨1 / N, by positivity, ?_⟩
  have hgap : 0 < l * Q - P := sub_pos.mpr hPQ
  rw [Filter.eventually_atTop]
  obtain ⟨n0, hn0⟩ := exists_nat_ge ((P + 1) * Q / (l * Q - P))
  refine ⟨n0, fun n hn => ?_⟩
  set m := n / Q + 1
  have hnm : n ≤ Q * m := by
    have := Nat.lt_div_mul_add (a := n) (show 0 < Q by omega)
    dsimp [m]; nlinarith [Nat.div_add_mod n Q, Nat.mod_lt n (show 0 < Q by omega)]
  have hPm : P * m ≤ ⌊l * n⌋₊ := by
    apply Nat.le_floor
    have hdiv : ((n / Q : ℕ) : ℝ) * Q ≤ n := by exact_mod_cast Nat.div_mul_le_self n Q
    have hn' : (P + 1) * Q / (l * Q - P) ≤ n := le_trans hn0 (by exact_mod_cast hn)
    rw [div_le_iff₀ hgap] at hn'
    have hQpos : (0 : ℝ) < Q := by linarith
    push_cast [m]
    -- P (n/Q + 1) ≤ P n / Q + P ≤ l n
    have h1 : (P : ℝ) * ((n / Q : ℕ) : ℝ) * Q ≤ P * n := by
      have := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ P by positivity); linarith
    nlinarith
  have hg := roth_fib_growth k J hJ m
  have hR1 : rothNumberNat n ≤ rothNumberNat (Q * m) := rothNumberNat.monotone hnm
  have hR2 : rothNumberNat (P * m) ≤ rothNumberNat ⌊l * n⌋₊ := rothNumberNat.monotone hPm
  have hNpos : (0 : ℝ) < N := by positivity
  have hg' : ((N : ℝ) + 1) * rothNumberNat (Q * m) ≤ N * rothNumberNat (P * m) := by
    have : ((N + 1 : ℕ) : ℝ) * rothNumberNat (Q * m) ≤ (N : ℕ) * rothNumberNat (P * m) := by
      exact_mod_cast (show (N + 1) * rothNumberNat (Q * m) ≤ N * rothNumberNat (P * m) from by
        simpa [N, add_assoc] using hg)
    push_cast at this; linarith
  have e1 : (1 + 1 / (N : ℝ)) * rothNumberNat n = ((N + 1) * rothNumberNat n) / N := by
    field_simp
  rw [e1, div_le_iff₀ hNpos]
  have a1 : ((rothNumberNat n : ℕ) : ℝ) ≤ rothNumberNat (Q * m) := by exact_mod_cast hR1
  have a2 : ((rothNumberNat (P * m) : ℕ) : ℝ) ≤ rothNumberNat ⌊l * n⌋₊ := by exact_mod_cast hR2
  nlinarith

/- ## The upstream `Erdos142.r 3` (bridge from research/erdos142-lib) -/

namespace OMA.Erdos142Lib

open Asymptotics Erdos142 Filter Real
open scoped Topology

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma r_mono {k : ℕ} (hk : 1 < k) : Monotone (r k) := by
  intro M N hMN
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk M
  rw [hcard]
  exact card_le_r (hS.trans (Finset.Icc_subset_Icc_right hMN)) hf

lemma r_add_le {k : ℕ} (hk : 1 < k) (M N : ℕ) :
    r k (M + N) ≤ r k M + r k N := by
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk (M + N)
  let L := S.filter (· ≤ M)
  let R := S.filter (fun x => ¬ x ≤ M)
  let U := (Finset.Icc 1 N).filter (fun x => M + x ∈ S)
  have hL : L.card ≤ r k M := by
    apply card_le_r
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
    · exact fun T hT hAP => hf T (hT.trans (Finset.filter_subset _ _)) hAP
  have hU : U.card ≤ r k N := by
    apply card_le_r (Finset.filter_subset _ _)
    rw [apFree_iff hk] at hf ⊢
    rintro ⟨a, d, hd, h⟩
    refine hf ⟨M + a, d, hd, fun i hi => ?_⟩
    change M + a + i * d ∈ S
    simpa only [add_assoc] using (Finset.mem_filter.mp (h i hi)).2
  have hR : R.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun x => x - M)
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      have hxN := (Finset.mem_Icc.mp (hS hxS)).2
      change x - M ∈ U
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by rwa [show M + (x - M) = x by omega]⟩
    · intro x hx y hy he
      have hxM := (Finset.mem_filter.mp hx).2
      have hyM := (Finset.mem_filter.mp hy).2
      change x - M = y - M at he
      omega
  calc
    r k (M + N) = L.card + R.card := hcard.trans
      (Finset.card_filter_add_card_filter_not (s := S) (· ≤ M)).symm
    _ ≤ r k M + r k N := Nat.add_le_add hL (hR.trans hU)

lemma r_mul_le {k : ℕ} (hk : 1 < k) (N q : ℕ) : r k (q * N) ≤ q * r k N := by
  induction q with
  | zero =>
    simp only [zero_mul]
    obtain ⟨S, hS, -, hcard⟩ := exists_maximizer hk 0
    rw [hcard]
    simpa using Finset.card_le_card hS
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (r_add_le hk (q * N) N).trans (Nat.add_le_add_right ih _)


lemma r_le_self (k N : ℕ) (hk : 1 < k) : r k N ≤ N := by
  obtain ⟨S, hS, -, hcard⟩ := exists_maximizer hk N
  rw [hcard]
  simpa using Finset.card_le_card hS

lemma one_le_r {k N : ℕ} (hk : 1 < k) (hN : 1 ≤ N) : 1 ≤ r k N := by
  have h : ({1} : Finset ℕ).card ≤ r k N := by
    apply card_le_r (by simpa using hN)
    rw [apFree_iff hk]
    rintro ⟨a, d, hd, h⟩
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    simp at h0 h1
    omega
  simpa using h

/-- A set free of `k`-term progressions is free of `(k+1)`-term progressions. -/
lemma r_le_r_succ {k : ℕ} (hk : 1 < k) (N : ℕ) : r k N ≤ r (k + 1) N := by
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk N
  rw [hcard]
  apply card_le_r hS
  rw [apFree_iff (by omega)]
  rw [apFree_iff hk] at hf
  rintro ⟨a, d, hd, h⟩
  exact hf ⟨a, d, hd, fun i hi => h i (by omega)⟩

/-- At length three the formal-conjectures predicate is Mathlib's `ThreeAPFree`. -/
lemma threeAPFree_iff {A : Set ℕ} : A.IsAPOfLengthFree ((3 : ℕ) : ℕ∞) ↔ ThreeAPFree A := by
  rw [apFree_iff (by norm_num)]
  constructor
  · intro hno a ha b hb c hc habc
    by_contra hab
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · refine hno ⟨a, b - a, by omega, fun i hi => ?_⟩
      interval_cases i
      · simpa using ha
      · simpa [show a + (b - a) = b by omega] using hb
      · simpa [show a + 2 * (b - a) = c by omega] using hc
    · refine hno ⟨c, a - b, by omega, fun i hi => ?_⟩
      interval_cases i
      · simpa using hc
      · simpa [show c + (a - b) = b by omega] using hb
      · simpa [show c + 2 * (a - b) = a by omega] using ha
  · rintro hA ⟨a, d, hd, h⟩
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    have h2 := h 2 (by omega)
    simp only [zero_mul, add_zero, one_mul] at h0 h1 h2
    have := hA h0 h1 h2 (by omega)
    omega

/-- The bridge: `Erdos142.r 3` is Mathlib's Roth number `rothNumberNat`. -/
theorem r_three_eq_rothNumberNat (N : ℕ) : r 3 N = rothNumberNat N := by
  have hI : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hroth : addRothNumber (Finset.Icc 1 N) = rothNumberNat N := by
    rw [hI, addRothNumber_Ico]
    simp
  rw [← hroth]
  apply le_antisymm
  · obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer (k := 3) (by norm_num) N
    rw [hcard]
    exact (threeAPFree_iff.mp hf).le_addRothNumber hS
  · obtain ⟨t, ht, hcard, hf⟩ := addRothNumber_spec (Finset.Icc 1 N)
    rw [← hcard]
    exact card_le_r ht (threeAPFree_iff.mpr hf)

/-- Uniform growth of `r 3` (the upstream Erdős #142 quantity) at every dilation
above the golden ratio. -/
theorem r_three_growth_above_golden (l : ℝ) (hl : Real.goldenRatio < l) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (1 + ε) * (r 3 n : ℝ) ≤ r 3 ⌊l * n⌋₊ := by
  simpa only [r_three_eq_rothNumberNat] using OMA.FibGrowth.roth_growth_above_golden l hl

theorem r_three_growth_13_8 (n : ℕ) : 9896 * r 3 (8 * n) ≤ 9895 * r 3 (13 * n) := by
  simpa only [r_three_eq_rothNumberNat] using Erdos142DoublingGrowth.roth_growth_13_8 n

end OMA.Erdos142Lib

/- ## Below the golden ratio: plateau descent plus a Behrend seed -/

namespace OMA.FibGrowth

open Finset

/-- No-carry product: `R(m) R(n) ≤ R((2m-1) n)`, using digits in base `2n-1`. -/
theorem roth_mul (m n : ℕ) (hm : 1 ≤ m) :
    rothNumberNat m * rothNumberNat n ≤ rothNumberNat ((2 * m - 1) * n) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  obtain ⟨A, hA, ca, fa⟩ := rothNumberNat_spec m
  obtain ⟨B, hB, cb, fb⟩ := rothNumberNat_spec n
  set q := 2 * n - 1 with hq
  have hq0 : 0 < q := by omega
  let f : ℕ × ℕ → ℕ := fun p => q * p.1 + p.2
  have hdiv (a b : ℕ) (hb : b < q) : (q * a + b) / q = a := by
    rw [Nat.mul_add_div hq0, Nat.div_eq_of_lt hb, Nat.add_zero]
  have hmod (a b : ℕ) (hb : b < q) : (q * a + b) % q = b := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have bB {b} (h : b ∈ B) : b < n := mem_range.mp (hB h)
  have aA {a} (h : a ∈ A) : a < m := mem_range.mp (hA h)
  have inj : Set.InjOn f ↑(A ×ˢ B) := by
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
    simp only [coe_product, Set.mem_prod, mem_coe] at hab hab'
    have hb := bB hab.2
    have hb' := bB hab'.2
    simp only [f] at h
    have e1 := hdiv a b (by omega)
    have e2 := hmod a b (by omega)
    rw [h] at e1 e2
    rw [hdiv a' b' (by omega)] at e1
    rw [hmod a' b' (by omega)] at e2
    rw [e1, e2]
  set U := (A ×ˢ B).image f
  have tag {v} (h : v ∈ U) : ∃ a ∈ A, ∃ b ∈ B, v = q * a + b := by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp h
    rw [mem_product] at hab
    exact ⟨a, hab.1, b, hab.2, rfl⟩
  have free : ThreeAPFree (↑U : Set ℕ) := by
    apply threeAPFree_iff_eq_right.mpr
    intro x hx y hy z hz eq
    obtain ⟨a1, ha1, b1, hb1, rfl⟩ := tag hx
    obtain ⟨a2, ha2, b2, hb2, rfl⟩ := tag hy
    obtain ⟨a3, ha3, b3, hb3, rfl⟩ := tag hz
    have l1 := bB hb1
    have l2 := bB hb2
    have l3 := bB hb3
    have e : q * (a1 + a3) + (b1 + b3) = q * (a2 + a2) + (b2 + b2) := by
      rw [Nat.mul_add, Nat.mul_add]; omega
    have eb : b1 + b3 = b2 + b2 := by
      have h' : (q * (a1 + a3) + (b1 + b3)) % q = (q * (a2 + a2) + (b2 + b2)) % q := by rw [e]
      rwa [hmod _ _ (by omega), hmod _ _ (by omega)] at h'
    have ea : a1 + a3 = a2 + a2 := by
      have h' : (q * (a1 + a3) + (b1 + b3)) / q = (q * (a2 + a2) + (b2 + b2)) / q := by rw [e]
      rwa [hdiv _ _ (by omega), hdiv _ _ (by omega)] at h'
    have h1 := threeAPFree_iff_eq_right.mp fa ha1 ha2 ha3 ea
    have h2 := threeAPFree_iff_eq_right.mp fb hb1 hb2 hb3 eb
    rw [h1, h2]
  apply free.le_rothNumberNat
  · intro v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := tag hv
    have := aA ha
    have := bB hb
    have : q * a ≤ q * (m - 1) := Nat.mul_le_mul_left q (by omega)
    have e : q * (m - 1) + n ≤ (2 * m - 1) * n := by
      rw [hq]
      rcases m with _ | m
      · omega
      · simp only [Nat.add_sub_cancel]
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
        rcases n with _ | n
        · omega
        · rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; nlinarith
    omega
  · rw [card_image_of_injOn inj, card_product, ca, cb]

/-- `i ↦ R(i n)` satisfies splitting, gluing and monotonicity. -/
theorem sgm_roth (n : ℕ) : SGM (fun i => (rothNumberNat (i * n) : ℤ)) where
  sub a b := by
    simp only [Nat.add_mul]
    exact_mod_cast rothNumberNat_add_le (a * n) (b * n)
  glue a b h := by
    rcases Nat.eq_zero_or_pos (b * n) with hb | hb
    · rw [hb, rothNumberNat_zero, Nat.cast_zero, add_zero]
      exact_mod_cast rothNumberNat.monotone (Nat.mul_le_mul_right n (by omega))
    · have := Erdos142DoublingGrowth.glue (a * n) (b * n) ((2 * a + b) * n) hb
        (Nat.mul_le_mul_right n h) (by nlinarith)
      exact_mod_cast this
  mono a b h := by
    exact_mod_cast rothNumberNat.monotone (Nat.mul_le_mul_right n h)

variable {F : ℕ → ℤ}

/-- Plateau error of the level-`j` interval `[F(2j+1) u, F(2j+2) u]` below φ. -/
def D' (F : ℕ → ℤ) (u j : ℕ) : ℤ := F (Nat.fib (2 * j + 2) * u) - F (Nat.fib (2 * j + 1) * u)

theorem level' (hF : SGM F) (J c j : ℕ) :
    2 ^ J * D' F (2 ^ (2 * J + 1) * c) j ≤
      2 ^ J * (4 * J + 1) * D' F (2 ^ (2 * J + 1) * c) (j + 1) +
        2 * F (Nat.fib (2 * j + 4) * (2 ^ (2 * J + 1) * c)) := by
  set u := 2 ^ (2 * J + 1) * c
  have f2 : Nat.fib (2 * j + 2) = Nat.fib (2 * j) + Nat.fib (2 * j + 1) := Nat.fib_add_two
  have f3 : Nat.fib (2 * j + 3) = Nat.fib (2 * j + 1) + Nat.fib (2 * j + 2) := Nat.fib_add_two
  have f4 : Nat.fib (2 * j + 4) = Nat.fib (2 * j + 2) + Nat.fib (2 * j + 3) := Nat.fib_add_two
  have h := descent hF (Nat.fib (2 * j + 2) * u) (Nat.fib (2 * j + 1) * u)
    (Nat.fib (2 * j) * c) J (by rw [f2]; dsimp [u]; ring)
  have e1 : 2 * (Nat.fib (2 * j + 2) * u) + Nat.fib (2 * j + 1) * u = Nat.fib (2 * j + 4) * u := by
    rw [f4, f3]; ring
  have e2 : Nat.fib (2 * j + 2) * u + Nat.fib (2 * j + 1) * u = Nat.fib (2 * j + 3) * u := by
    rw [f3]; ring
  rw [e1, e2] at h
  unfold D'
  rw [show 2 * (j + 1) + 2 = 2 * j + 4 by ring, show 2 * (j + 1) + 1 = 2 * j + 3 by ring]
  exact h

theorem chain' (hF : SGM F) (J c K : ℕ) : ∀ t j : ℕ, j + t = K →
    2 ^ J * D' F (2 ^ (2 * J + 1) * c) j ≤
      2 ^ J * (4 * J + 1) ^ t * D' F (2 ^ (2 * J + 1) * c) K +
        2 * t * (4 * J + 1) ^ t * F (Nat.fib (2 * K + 2) * (2 ^ (2 * J + 1) * c)) := by
  set u := 2 ^ (2 * J + 1) * c
  intro t
  induction t with
  | zero => intro j hj; subst hj; simp
  | succ t ih =>
    intro j hj
    have hl := level' hF J c j
    have hi := ih (j + 1) (by omega)
    set B : ℤ := 4 * J + 1
    have hB : 1 ≤ B := by dsimp [B]; omega
    have hBt : (1 : ℤ) ≤ B ^ (t + 1) := one_le_pow₀ hB
    set Y := F (Nat.fib (2 * K + 2) * u)
    have hXY : F (Nat.fib (2 * j + 4) * u) ≤ Y :=
      hF.mono _ _ (Nat.mul_le_mul_right _ (Nat.fib_mono (by omega)))
    have hY : 0 ≤ Y := hF.nonneg _
    have k1 := mul_le_mul_of_nonneg_left hi (show (0 : ℤ) ≤ B by omega)
    have k2 : F (Nat.fib (2 * j + 4) * u) ≤ B ^ (t + 1) * Y := by nlinarith
    have e : B ^ (t + 1) = B ^ t * B := pow_succ B t
    push_cast
    rw [e] at k2 ⊢
    nlinarith

/-- Growth just below the golden ratio, from a seed `s F(i) ≤ F(L i)` with `s > 2^K`. -/
theorem below_growth (hF : SGM F) (K J L : ℕ) (hL : L ≤ Nat.fib (2 * K + 1))
    (hseed : ∀ i, (2 ^ K + 1) * F i ≤ F (L * i))
    (hJ : 4 * 2 ^ K * (2 ^ K + 1) * K * (4 * J + 1) ^ K ≤ 2 ^ J) :
    (2 ^ (K + 1) * (2 ^ K + 1) * (4 * J + 1) ^ K + 2 : ℤ) *
        F (Nat.fib (2 * K + 1) * 2 ^ (2 * J + 1)) ≤
      (2 ^ (K + 1) * (2 ^ K + 1) * (4 * J + 1) ^ K + 1) *
        F (Nat.fib (2 * K + 2) * 2 ^ (2 * J + 1)) := by
  have hu : 2 ^ (2 * J + 1) = 2 ^ (2 * J + 1) * 1 := by ring
  rw [hu]
  set u := 2 ^ (2 * J + 1) * 1
  set B : ℤ := 4 * J + 1
  set T : ℤ := 2 ^ J
  have hB : 1 ≤ B := by dsimp [B]; omega
  set W := F (Nat.fib (2 * K + 1) * u)
  set X := F (Nat.fib (2 * K + 2) * u)
  have hDK : D' F u K = X - W := rfl
  have hWX : W ≤ X := hF.mono _ _ (Nat.mul_le_mul_right _ (Nat.fib_mono (by omega)))
  have hW0 : 0 ≤ W := hF.nonneg _
  set Z : ℤ := T * B ^ K * (X - W) + 2 * K * B ^ K * X
  -- uniform bound on the plateau errors
  have hZ : ∀ j, j ≤ K → T * D' F u j ≤ Z := by
    intro j hj
    have h := chain' hF J 1 K (K - j) j (by omega)
    rw [hDK] at h
    have hBt : B ^ (K - j) ≤ B ^ K := pow_le_pow_right₀ hB (by omega)
    have hX0 : 0 ≤ X := hF.nonneg _
    have m1 : T * B ^ (K - j) * (X - W) ≤ T * B ^ K * (X - W) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact mul_le_mul_of_nonneg_left hBt (by positivity)
    have m2 : 2 * ((K - j : ℕ) : ℤ) * B ^ (K - j) * X ≤ 2 * K * B ^ K * X := by
      apply mul_le_mul_of_nonneg_right _ hX0
      have : ((K - j : ℕ) : ℤ) ≤ K := by exact_mod_cast Nat.sub_le K j
      have := mul_le_mul this hBt (by positivity) (by positivity)
      linear_combination 2 * this
    dsimp [Z, T]; linarith
  -- heights at most double per level
  have hH : ∀ m, m ≤ K → T * F (Nat.fib (2 * m + 1) * u) + Z ≤ 2 ^ m * (T * F u + Z) := by
    intro m
    induction m with
    | zero => intro _; simp [Nat.fib_one]
    | succ m ih =>
      intro hm
      have ih := ih (by omega)
      have hs := hF.sub (Nat.fib (2 * m + 2) * u) (Nat.fib (2 * m + 1) * u)
      have hf : Nat.fib (2 * (m + 1) + 1) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring]; exact Nat.fib_add_two
      rw [show Nat.fib (2 * m + 2) * u + Nat.fib (2 * m + 1) * u = Nat.fib (2 * (m + 1) + 1) * u by
        rw [hf]; ring] at hs
      have hz := hZ m (by omega)
      unfold D' at hz
      have hT : (0 : ℤ) ≤ T := by positivity
      have := mul_le_mul_of_nonneg_left hs hT
      rw [pow_succ]
      linear_combination this + hz + 2 * ih
  have hK : T * W + Z ≤ 2 ^ K * (T * F u + Z) := hH K le_rfl
  have hZ0 : 0 ≤ Z := by
    have hX0 : 0 ≤ X := hF.nonneg _
    have : (0 : ℤ) ≤ B ^ K := by positivity
    dsimp [Z]
    have := mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ T by positivity) this) (show (0 : ℤ) ≤ X - W by linarith)
    have := mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ 2 * K by positivity) (show (0 : ℤ) ≤ B ^ K by positivity)) hX0
    linarith
  -- seed
  have hseedK : (2 ^ K + 1) * F u ≤ W := by
    have := hseed u
    have hm := hF.mono (L * u) (Nat.fib (2 * K + 1) * u) (Nat.mul_le_mul_right _ hL)
    linarith
  have hT : (0 : ℤ) < T := by positivity
  set S : ℤ := 2 ^ K
  have hS : (1 : ℤ) ≤ S := one_le_pow₀ (by norm_num)
  have hJ' : 4 * S * (S + 1) * K * B ^ K ≤ T := by dsimp [S, B, T]; exact_mod_cast hJ
  -- (S+1) T W + (S+1) Z ≤ S T (S+1) F u + S (S+1) Z ≤ S T W + S (S+1) Z
  have c1 := mul_le_mul_of_nonneg_left hK (show (0 : ℤ) ≤ S + 1 by positivity)
  have c2 := mul_le_mul_of_nonneg_left hseedK (show (0 : ℤ) ≤ S * T by positivity)
  have main : T * W ≤ S * (S + 1) * Z := by
    have h3 := mul_nonneg (show (0 : ℤ) ≤ S + 1 by positivity) hZ0
    linear_combination c1 + c2 + h3
  have hBK : (1 : ℤ) ≤ B ^ K := one_le_pow₀ hB
  have g1 : 2 * (S * (S + 1) * (2 * K * B ^ K * W)) ≤ T * W := by
    have := mul_le_mul_of_nonneg_right hJ' hW0; linear_combination this
  have g2 : 2 * (S * (S + 1) * (2 * K * B ^ K * (X - W))) ≤ T * (X - W) := by
    have := mul_le_mul_of_nonneg_right hJ' (show (0 : ℤ) ≤ X - W by linarith); linear_combination this
  have fin : T * W ≤ T * ((2 * S * (S + 1) * B ^ K + 1) * (X - W)) := by
    simp only [Z] at main; linear_combination 2 * main + g1 + g2
  have := le_of_mul_le_mul_left fin hT
  have e : (2 : ℤ) ^ (K + 1) = 2 * S := by rw [pow_succ]; ring
  rw [e]
  linear_combination this

theorem exists_J' (C K : ℕ) : ∃ J, C * (4 * J + 1) ^ K ≤ 2 ^ J := by
  set C' : ℝ := C * 5 ^ K + 1
  have hC : 0 < C' := by positivity
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt K (by norm_num : (1 : ℝ) < 2)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / C' by positivity))
  obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.mp ht
  refine ⟨max J0 1, ?_⟩
  set J := max J0 1
  have hJ1 : 1 ≤ J := le_max_right _ _
  have h := hJ0 J (le_max_left _ _)
  have h2 : (0 : ℝ) < 2 ^ J := by positivity
  rw [div_lt_div_iff₀ h2 hC, one_mul] at h
  have h5 : ((4 * J + 1 : ℕ) : ℝ) ^ K ≤ 5 ^ K * (J : ℝ) ^ K := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    push_cast; linarith
  have : ((C * (4 * J + 1) ^ K : ℕ) : ℝ) ≤ 2 ^ J := by
    push_cast
    have hk : (0 : ℝ) ≤ C := by positivity
    have := mul_le_mul_of_nonneg_left h5 hk
    push_cast at this
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ J by positivity) K]
  exact_mod_cast this

/-- From growth on multiples `(N+1) R(Q m) ≤ N R(P m)` to growth at every real
dilation `l > P/Q`, for all large `n`. -/
theorem eventually_of_multiples (P Q N : ℕ) (hQ1 : 1 ≤ Q) (hN : 1 ≤ N)
    (hg : ∀ m, (N + 1) * rothNumberNat (Q * m) ≤ N * rothNumberNat (P * m))
    (l : ℝ) (hPQ : (P : ℝ) < l * Q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (1 + ε) * (rothNumberNat n : ℝ) ≤ rothNumberNat ⌊l * n⌋₊ := by
  have hQ : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  refine ⟨1 / N, by positivity, ?_⟩
  have hgap : 0 < l * Q - P := sub_pos.mpr hPQ
  rw [Filter.eventually_atTop]
  obtain ⟨n0, hn0⟩ := exists_nat_ge ((P + 1) * Q / (l * Q - P))
  refine ⟨n0, fun n hn => ?_⟩
  set m := n / Q + 1
  have hnm : n ≤ Q * m := by
    dsimp [m]; nlinarith [Nat.div_add_mod n Q, Nat.mod_lt n (show 0 < Q by omega)]
  have hPm : P * m ≤ ⌊l * n⌋₊ := by
    apply Nat.le_floor
    have hdiv : ((n / Q : ℕ) : ℝ) * Q ≤ n := by exact_mod_cast Nat.div_mul_le_self n Q
    have hn' : (P + 1) * Q / (l * Q - P) ≤ n := le_trans hn0 (by exact_mod_cast hn)
    rw [div_le_iff₀ hgap] at hn'
    have hQpos : (0 : ℝ) < Q := by linarith
    push_cast [m]
    have h1 : (P : ℝ) * ((n / Q : ℕ) : ℝ) * Q ≤ P * n := by
      have := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ P by positivity); linarith
    nlinarith
  have hR1 : rothNumberNat n ≤ rothNumberNat (Q * m) := rothNumberNat.monotone hnm
  have hR2 : rothNumberNat (P * m) ≤ rothNumberNat ⌊l * n⌋₊ := rothNumberNat.monotone hPm
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hg' : ((N : ℝ) + 1) * rothNumberNat (Q * m) ≤ N * rothNumberNat (P * m) := by
    exact_mod_cast hg m
  have e1 : (1 + 1 / (N : ℝ)) * rothNumberNat n = ((N + 1) * rothNumberNat n) / N := by
    field_simp
  rw [e1, div_le_iff₀ hNpos]
  have a1 : ((rothNumberNat n : ℕ) : ℝ) ≤ rothNumberNat (Q * m) := by exact_mod_cast hR1
  have a2 : ((rothNumberNat (P * m) : ℕ) : ℝ) ≤ rothNumberNat ⌊l * n⌋₊ := by exact_mod_cast hR2
  nlinarith

set_option exponentiation.threshold 600 in
theorem fib_461 : 2 ^ 318 - 1 ≤ Nat.fib 461 := by
  norm_num

theorem behrend_seed : 2 ^ 230 + 1 ≤ rothNumberNat (2 ^ 317) := by
  have hB := Behrend.roth_lower_bound (N := 2 ^ 317)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hB
  have hl1 := Real.log_two_lt_d9
  have hl2 := Real.log_two_gt_d9
  have hsq : √((317 : ℕ) * Real.log 2) ≤ 14.83 := by
    rw [Real.sqrt_le_left (by norm_num)]
    push_cast; nlinarith
  have hexp : Real.exp (4 * 14.83) ≤ 2 ^ 86 := by
    have : (2 : ℝ) ^ 86 = Real.exp (86 * Real.log 2) := by
      rw [show (86 : ℝ) * Real.log 2 = ((86 : ℕ) : ℝ) * Real.log 2 by norm_num,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this, Real.exp_le_exp]
    nlinarith
  have key : (2 : ℝ) ^ 231 ≤ 2 ^ 317 * Real.exp (-4 * √((317 : ℕ) * Real.log 2)) := by
    have h1 : Real.exp (-(4 * 14.83)) ≤ Real.exp (-4 * √((317 : ℕ) * Real.log 2)) := by
      rw [Real.exp_le_exp]; linarith
    have h2 : (2 : ℝ) ^ 231 * Real.exp (4 * 14.83) ≤ 2 ^ 317 := by
      have := mul_le_mul_of_nonneg_left hexp (show (0 : ℝ) ≤ 2 ^ 231 by positivity)
      rw [← pow_add] at this
      exact this
    rw [Real.exp_neg] at h1
    have hpos := Real.exp_pos (4 * 14.83)
    have h3 : (2 : ℝ) ^ 231 ≤ 2 ^ 317 * (Real.exp (4 * 14.83))⁻¹ := by
      rw [le_mul_inv_iff₀ hpos]; exact h2
    calc (2 : ℝ) ^ 231 ≤ 2 ^ 317 * (Real.exp (4 * 14.83))⁻¹ := h3
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have : ((2 ^ 230 + 1 : ℕ) : ℝ) ≤ rothNumberNat (2 ^ 317) := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have : (2 : ℝ) ^ 230 + 1 ≤ 2 ^ 231 := by norm_num
    linarith
  exact_mod_cast this


end OMA.FibGrowth

namespace OMA.FibGrowth

/-- Step 1: the seed inequality for `i ↦ R(i n)`. -/
theorem seed_mul (K m n : ℕ) (hm : 1 ≤ m) (hs : 2 ^ K + 1 ≤ rothNumberNat m) (i : ℕ) :
    (2 ^ K + 1 : ℤ) * (rothNumberNat (i * n) : ℤ) ≤ (rothNumberNat ((2 * m - 1) * i * n) : ℤ) := by
  have h1 := roth_mul m (i * n) hm
  have h2 := Nat.mul_le_mul_right (rothNumberNat (i * n)) hs
  rw [← Nat.mul_assoc] at h1
  exact_mod_cast le_trans h2 h1

/-- Step 2: the abstract descent applied to `i ↦ R(i n)`, still over `ℤ`. -/
theorem below_on_multiples (K m J n : ℕ) (hm : 1 ≤ m) (hs : 2 ^ K + 1 ≤ rothNumberNat m)
    (hL : 2 * m - 1 ≤ Nat.fib (2 * K + 1))
    (hJ : 4 * 2 ^ K * (2 ^ K + 1) * K * (4 * J + 1) ^ K ≤ 2 ^ J) :
    (2 ^ (K + 1) * (2 ^ K + 1) * (4 * J + 1) ^ K + 2 : ℤ) *
        (rothNumberNat (Nat.fib (2 * K + 1) * 2 ^ (2 * J + 1) * n) : ℤ) ≤
      (2 ^ (K + 1) * (2 ^ K + 1) * (4 * J + 1) ^ K + 1) *
        (rothNumberNat (Nat.fib (2 * K + 2) * 2 ^ (2 * J + 1) * n) : ℤ) :=
  below_growth (sgm_roth n) K J (2 * m - 1) hL (seed_mul K m n hm hs) hJ

/-- Step 3: the same inequality over `ℕ`. -/
theorem below_on_multiples_nat (K m J n : ℕ) (hm : 1 ≤ m) (hs : 2 ^ K + 1 ≤ rothNumberNat m)
    (hL : 2 * m - 1 ≤ Nat.fib (2 * K + 1))
    (hJ : 4 * 2 ^ K * (2 ^ K + 1) * K * (4 * J + 1) ^ K ≤ 2 ^ J) :
    (2 ^ (K + 1) * (2 ^ K + 1) * (4 * J + 1) ^ K + 1 + 1) *
        rothNumberNat (Nat.fib (2 * K + 1) * 2 ^ (2 * J + 1) * n) ≤
      (2 ^ (K + 1) * (2 ^ K + 1) * (4 * J + 1) ^ K + 1) *
        rothNumberNat (Nat.fib (2 * K + 2) * 2 ^ (2 * J + 1) * n) := by
  have h := below_on_multiples K m J n hm hs hL hJ
  rw [add_assoc] at ⊢
  zify
  rw [show (1 : ℤ) + 1 = 2 by norm_num]
  exact h

/-- Step 4: growth on multiples from any seed. -/
theorem growth_of_seed (K m : ℕ) (hm : 1 ≤ m) (hs : 2 ^ K + 1 ≤ rothNumberNat m)
    (hL : 2 * m - 1 ≤ Nat.fib (2 * K + 1)) :
    ∃ N u : ℕ, 1 ≤ N ∧ 1 ≤ u ∧ ∀ n, (N + 1) * rothNumberNat (Nat.fib (2 * K + 1) * u * n) ≤
      N * rothNumberNat (Nat.fib (2 * K + 2) * u * n) := by
  obtain ⟨J, hJ⟩ := exists_J' (4 * 2 ^ K * (2 ^ K + 1) * K) K
  exact ⟨_, _, Nat.le_add_left 1 _, Nat.one_le_two_pow,
    fun n => below_on_multiples_nat K m J n hm hs hL hJ⟩

/-- Step 5: the parameters of the Behrend seed fit Fibonacci index 461. -/
theorem seed_fits : 2 * 2 ^ 317 - 1 ≤ Nat.fib (2 * 230 + 1) := by
  rw [show 2 * 230 + 1 = 461 by norm_num, ← pow_succ']
  exact fib_461

/-- Step 6: growth on multiples at `F(462)/F(461)`. -/
theorem growth_461 : ∃ N u : ℕ, 1 ≤ N ∧ 1 ≤ u ∧ ∀ n,
    (N + 1) * rothNumberNat (Nat.fib 461 * u * n) ≤ N * rothNumberNat (Nat.fib 462 * u * n) := by
  have h := growth_of_seed 230 (2 ^ 317) Nat.one_le_two_pow behrend_seed seed_fits
  rw [show 2 * 230 + 1 = 461 by norm_num, show 2 * 230 + 2 = 462 by norm_num] at h
  exact h

/-- Step 7: **growth strictly below the golden ratio.** For every real
`l > F(462)/F(461)` (a number below `φ`) there is `ε > 0` with
`(1+ε) R(n) ≤ R(⌊l n⌋)` for all large `n`. -/
theorem roth_growth_below_golden (l : ℝ) (hl : (Nat.fib 462 : ℝ) < l * Nat.fib 461) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (1 + ε) * (rothNumberNat n : ℝ) ≤ rothNumberNat ⌊l * n⌋₊ := by
  obtain ⟨N, u, hN, hu, hg⟩ := growth_461
  have hf : 0 < Nat.fib 461 := Nat.fib_pos.mpr (by norm_num)
  have hQ : 1 ≤ Nat.fib 461 * u := Nat.mul_pos hf hu
  apply eventually_of_multiples (Nat.fib 462 * u) (Nat.fib 461 * u) N hQ hN hg l
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have := mul_lt_mul_of_pos_right hl hu'
  rw [Nat.cast_mul, Nat.cast_mul]
  linarith [this, show l * (Nat.fib 461 : ℝ) * u = l * ((Nat.fib 461 : ℝ) * u) by ring]

theorem fib_ratio_lt_golden : (Nat.fib 462 : ℝ) < Real.goldenRatio * Nat.fib 461 := by
  have h := Real.fib_succ_sub_goldenRatio_mul_fib 461
  have hneg : Real.goldenConj ^ 461 < 0 := Odd.pow_neg ⟨230, rfl⟩ Real.goldenConj_neg
  generalize Real.goldenConj ^ 461 = c at h hneg
  generalize hA : ((Nat.fib (461 + 1) : ℕ) : ℝ) = A at h ⊢
  linarith

/-- A midpoint between `A/C` and `B` lies strictly between them. -/
theorem mid_aux (A B C : ℝ) (hC : 0 < C) (h : A < B * C) :
    A < (A / C + B) / 2 * C ∧ (A / C + B) / 2 < B := by
  have e : (A / C + B) / 2 * C = (A + B * C) / 2 := by
    rw [div_mul_eq_mul_div, add_mul, div_mul_cancel₀ A hC.ne']
  have h2 : A / C < B := by rw [div_lt_iff₀ hC]; linarith
  constructor
  · rw [e]; linarith
  · linarith

/-- There is a dilation strictly below the golden ratio with uniform growth. -/
theorem exists_growth_below_golden : ∃ l : ℝ, l < Real.goldenRatio ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ᶠ n : ℕ in Filter.atTop, (1 + ε) * (rothNumberNat n : ℝ) ≤ rothNumberNat ⌊l * n⌋₊ := by
  have hpos : (0 : ℝ) < Nat.fib 461 := by exact_mod_cast Nat.fib_pos.mpr (by norm_num)
  have hm := mid_aux _ _ _ hpos fib_ratio_lt_golden
  exact ⟨_, hm.2, roth_growth_below_golden _ hm.1⟩

end OMA.FibGrowth

/-- Growth of the upstream `r 3` at a dilation strictly below the golden ratio. -/
theorem OMA.Erdos142Lib.r_three_growth_below_golden : ∃ l : ℝ, l < Real.goldenRatio ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (1 + ε) * (Erdos142.r 3 n : ℝ) ≤ Erdos142.r 3 ⌊l * n⌋₊ := by
  simpa only [OMA.Erdos142Lib.r_three_eq_rothNumberNat] using
    OMA.FibGrowth.exists_growth_below_golden

namespace SeedCount

/-- Reduced energy of digit `v ∈ [0,36)`: `((2v-35)^2 - 1)/8`, a triangular number. -/
def val (v : ℕ) : ℕ := if v < 18 then (17 - v) * (18 - v) / 2 else (v - 18) * (v - 17) / 2

def vals : List ℕ := List.ofFn (fun a : Fin 36 => val a)

/-- Pointwise sum of coefficient lists. -/
def addL : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addL p q

/-- Multiply by `X^x` and truncate to length `n`. -/
def shiftT (n x : ℕ) (p : List ℕ) : List ℕ := (List.replicate x 0 ++ p).take n

/-- One digit: `p ↦ Σ_{x ∈ vals} X^x p`, truncated to length `n`. -/
def step (n : ℕ) (p : List ℕ) : List ℕ := vals.foldl (fun acc x => addL acc (shiftT n x p)) []

def poly (n : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | d + 1 => step n (poly n d)

def coeff (n d e : ℕ) : ℕ := (poly n d).getD e 0

/- ### The list computation agrees with a recursive count -/

/-- Number of digit words of length `d` with reduced energy `e`, by recursion. -/
def cnt : ℕ → ℕ → ℕ
  | 0, e => if e = 0 then 1 else 0
  | d + 1, e => (vals.map (fun x => if x ≤ e then cnt d (e - x) else 0)).sum

theorem getD_addL : ∀ (p q : List ℕ) (i : ℕ),
    (addL p q).getD i 0 = p.getD i 0 + q.getD i 0
  | [], q, i => by simp [addL]
  | a :: p, [], i => by simp [addL]
  | a :: p, b :: q, i => by
    cases i with
    | zero => simp [addL]
    | succ i =>
      simp only [addL, List.getD_cons_succ]
      exact getD_addL p q i

theorem getD_shiftT (n x : ℕ) (p : List ℕ) (i : ℕ) (hi : i < n) :
    (shiftT n x p).getD i 0 = if x ≤ i then p.getD (i - x) 0 else 0 := by
  unfold shiftT
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hi]
  split_ifs with h
  · rw [List.getElem?_append_right (by simpa using h)]
    simp [List.getD_eq_getElem?_getD]
  · rw [List.getElem?_append_left (by simp; omega)]
    simp [show i < x by omega]

theorem getD_foldl (n i : ℕ) (hi : i < n) (p : List ℕ) : ∀ (xs : List ℕ) (acc : List ℕ),
    (xs.foldl (fun acc x => addL acc (shiftT n x p)) acc).getD i 0 =
      acc.getD i 0 + (xs.map (fun x => if x ≤ i then p.getD (i - x) 0 else 0)).sum
  | [], acc => by simp
  | x :: xs, acc => by
    rw [List.foldl_cons, getD_foldl n i hi p xs, getD_addL, getD_shiftT n x p i hi]
    simp [List.map_cons, List.sum_cons]
    ring

theorem coeff_eq_cnt (n : ℕ) : ∀ d e, e < n → coeff n d e = cnt d e
  | 0, e, _ => by
    cases e <;> simp [coeff, poly, cnt]
  | d + 1, e, he => by
    unfold coeff
    rw [poly, step, getD_foldl n e he, List.getD_nil, zero_add, cnt]
    congr 1
    apply List.map_congr_left
    intro x _
    split_ifs with h
    · exact coeff_eq_cnt n d (e - x) (by omega)
    · rfl

/- ### The recursive count is the number of digit words on the sphere -/

/-- Reduced energy of a digit word. -/
def energy {d : ℕ} (w : Fin d → Fin 36) : ℕ := ∑ i, val (w i)

theorem card_energy : ∀ d e,
    (Finset.univ.filter (fun w : Fin d → Fin 36 => energy w = e)).card = cnt d e
  | 0, e => by
    by_cases he : e = 0
    · subst he; simp [energy, cnt]
    · simp [energy, cnt, he, Ne.symm he]
  | d + 1, e => by
    rw [cnt, vals, List.map_ofFn, List.sum_ofFn]
    rw [Finset.card_filter]
    rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => Fin 36)).sum_comp]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Function.comp, Fin.consEquiv_apply, energy, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    split_ifs with h
    · rw [← card_energy d (e - val a), Finset.card_filter]
      apply Finset.sum_congr rfl
      intro w _
      simp only [energy]
      congr 1
      apply propext
      omega
    · apply Finset.sum_eq_zero
      intro w _
      rw [if_neg]
      omega

/-- The kernel-computed coefficient counts the sphere layer. -/
theorem card_sphere_eq_coeff :
    (Finset.univ.filter (fun w : Fin 13 → Fin 36 => energy w = 684)).card =
      coeff 685 13 684 := by
  rw [card_energy, coeff_eq_cnt 685 13 684 (by norm_num)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel evaluation of the 13-digit coefficient (about 40 s). -/
theorem coeff_value : coeff 685 13 684 = 387740249305636864 := by decide

/-- **The seed size**: 387,740,249,305,636,864 digit words lie on the sphere layer. -/
theorem card_sphere :
    (Finset.univ.filter (fun w : Fin 13 → Fin 36 => energy w = 684)).card =
      387740249305636864 := by
  rw [card_sphere_eq_coeff, coeff_value]


open Finset

/-- Radix-71 encoding of a digit word. -/
def enc {d : ℕ} (w : Fin d → Fin 36) : ℕ := ∑ i, (w i : ℕ) * 71 ^ (i : ℕ)

theorem enc_cons {d : ℕ} (a : Fin 36) (w : Fin d → Fin 36) :
    enc (Fin.cons a w : Fin (d + 1) → Fin 36) = a + 71 * enc w := by
  simp only [enc, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
    mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- No carries: a midpoint relation between encodings holds digit by digit. -/
theorem enc_mid : ∀ {d : ℕ} (x y z : Fin d → Fin 36),
    enc x + enc z = enc y + enc y → ∀ i, (x i : ℕ) + z i = y i + y i
  | 0, _, _, _, _, i => i.elim0
  | d + 1, x, y, z, h, i => by
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, ← Fin.cons_self_tail z] at h
    rw [enc_cons, enc_cons, enc_cons] at h
    have hx := (x 0).isLt
    have hy := (y 0).isLt
    have hz := (z 0).isLt
    have h0 : (x 0 : ℕ) + z 0 = y 0 + y 0 := by omega
    have ht : enc (Fin.tail x) + enc (Fin.tail z) = enc (Fin.tail y) + enc (Fin.tail y) := by
      omega
    refine Fin.cases h0 (fun j => ?_) i
    exact enc_mid (Fin.tail x) (Fin.tail y) (Fin.tail z) ht j

theorem enc_inj : ∀ {d : ℕ} (x y : Fin d → Fin 36), enc x = enc y → x = y
  | 0, x, y, _ => funext fun i => i.elim0
  | d + 1, x, y, h => by
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y] at h ⊢
    rw [enc_cons, enc_cons] at h
    have hx := (x 0).isLt
    have hy := (y 0).isLt
    have h0 : x 0 = y 0 := Fin.ext (by omega)
    have ht := enc_inj (Fin.tail x) (Fin.tail y) (by omega)
    rw [h0, ht]

theorem val_sq (v : Fin 36) : (8 * val v + 1 : ℤ) = (2 * (v : ℤ) - 35) ^ 2 := by
  revert v; decide

/-- Sphere rigidity: digitwise midpoints on one energy layer are trivial. -/
theorem sphere_rigid {d : ℕ} (x y z : Fin d → Fin 36) (E : ℕ)
    (hx : energy x = E) (hy : energy y = E) (hz : energy z = E)
    (hm : ∀ i, (x i : ℕ) + z i = y i + y i) : x = z := by
  have hsq (w : Fin d → Fin 36) (hw : energy w = E) :
      ∑ i, (2 * ((w i : ℕ) : ℤ) - 35) ^ 2 = 8 * (E : ℤ) + (d : ℤ) := by
    calc ∑ i, (2 * ((w i : ℕ) : ℤ) - 35) ^ 2 = ∑ i, (8 * (val (w i) : ℤ) + 1) := by
          apply Finset.sum_congr rfl; intro i _; rw [val_sq]
      _ = 8 * (E : ℤ) + (d : ℤ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hw]
          simp [energy]
  have key : ∑ i, ((2 * ((x i : ℕ) : ℤ) - 35) - (2 * ((z i : ℕ) : ℤ) - 35)) ^ 2 = 0 := by
    have e : ∀ i, ((2 * ((x i : ℕ) : ℤ) - 35) - (2 * ((z i : ℕ) : ℤ) - 35)) ^ 2 =
        2 * (2 * ((x i : ℕ) : ℤ) - 35) ^ 2 + 2 * (2 * ((z i : ℕ) : ℤ) - 35) ^ 2 -
          4 * (2 * ((y i : ℕ) : ℤ) - 35) ^ 2 := by
      intro i
      have := hm i
      have h' : ((x i : ℕ) : ℤ) + ((z i : ℕ) : ℤ) = 2 * ((y i : ℕ) : ℤ) := by exact_mod_cast (by omega : (x i : ℕ) + z i = 2 * y i)
      have hz' : ((z i : ℕ) : ℤ) = 2 * ((y i : ℕ) : ℤ) - ((x i : ℕ) : ℤ) := by linarith
      rw [hz']; ring
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsq x hx, hsq z hz, hsq y hy]
    ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp key
  funext i
  have := hall i (Finset.mem_univ i)
  have h2 : ((x i : ℕ) : ℤ) = ((z i : ℕ) : ℤ) := by nlinarith [sq_nonneg (((x i : ℕ) : ℤ) - ((z i : ℕ) : ℤ))]
  exact Fin.ext (by exact_mod_cast h2)

/-- The seed: encodings of the energy-`E` layer of `Fin d → Fin 36`. -/
def seedOf (d E : ℕ) : Finset ℕ :=
  (univ.filter (fun w : Fin d → Fin 36 => energy w = E)).image enc

theorem mem_seedOf {d E v : ℕ} (hv : v ∈ seedOf d E) :
    ∃ w : Fin d → Fin 36, energy w = E ∧ enc w = v := by
  unfold seedOf at hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  exact ⟨w, (Finset.mem_filter.mp hw).2, rfl⟩

theorem seedOf_free (d E : ℕ) : ThreeAPFree (seedOf d E : Set ℕ) := by
  apply threeAPFree_iff_eq_right.mpr
  intro a ha b hb c hc h
  obtain ⟨x, hx, rfl⟩ := mem_seedOf (Finset.mem_coe.mp ha)
  obtain ⟨y, hy, rfl⟩ := mem_seedOf (Finset.mem_coe.mp hb)
  obtain ⟨z, hz, rfl⟩ := mem_seedOf (Finset.mem_coe.mp hc)
  have hm := enc_mid x y z h
  have hxz := sphere_rigid x y z E hx hy hz hm
  subst hxz
  have : enc x = enc y := by omega
  rw [this]

theorem seedOf_card (d E : ℕ) :
    (seedOf d E).card = (univ.filter (fun w : Fin d → Fin 36 => energy w = E)).card := by
  unfold seedOf
  exact card_image_of_injective _ (fun x y h => enc_inj x y h)

set_option maxRecDepth 100000 in
theorem enc_le (w : Fin 13 → Fin 36) : enc w ≤ (71 ^ 13 - 1) / 2 := by
  have : enc w ≤ ∑ i : Fin 13, 35 * 71 ^ (i : ℕ) := by
    apply Finset.sum_le_sum
    intro i _
    exact Nat.mul_le_mul_right _ (by have := (w i).isLt; omega)
  calc enc w ≤ _ := this
    _ = (71 ^ 13 - 1) / 2 := by simp [Fin.sum_univ_succ]

/-- Generic seed bound: a sphere layer whose encodings stay below `N`. -/
theorem layer_le_roth (d E N : ℕ) (hN : ∀ w : Fin d → Fin 36, enc w < N) :
    (univ.filter (fun w : Fin d → Fin 36 => energy w = E)).card ≤ rothNumberNat N := by
  rw [← seedOf_card]
  apply ThreeAPFree.le_rothNumberNat _ (seedOf_free d E) _ rfl
  intro v hv
  obtain ⟨w, _, hw⟩ := mem_seedOf hv
  rw [← hw]
  exact hN w

theorem enc_lt (w : Fin 13 → Fin 36) : enc w < (71 ^ 13 + 1) / 2 := by
  have h1 := enc_le w
  have h71 : (71 : ℕ) ^ 13 % 2 = 1 := by norm_num
  generalize (71 : ℕ) ^ 13 = P at h1 h71 ⊢
  omega

/-- **The sphere seed**: `R((71^13+1)/2) ≥ 2^58 + 1`. -/
theorem sphere_seed : 2 ^ 58 + 1 ≤ rothNumberNat ((71 ^ 13 + 1) / 2) := by
  have h := layer_le_roth 13 684 ((71 ^ 13 + 1) / 2) enc_lt
  rw [card_sphere] at h
  calc 2 ^ 58 + 1 ≤ 387740249305636864 := by norm_num
    _ ≤ _ := h

end SeedCount

/- ## Sharper below-φ growth from the radix-71 sphere seed -/

namespace OMA.FibGrowth

/-- The sphere seed fits under Fibonacci level `K = 58`: `2m - 1 = 71^13 ≤ F(117)`. -/
theorem sphere_fits : 2 * ((71 ^ 13 + 1) / 2) - 1 ≤ Nat.fib (2 * 58 + 1) := by
  rw [show 2 * 58 + 1 = 117 by norm_num,
    show 2 * ((71 ^ 13 + 1) / 2) - 1 = 71 ^ 13 by norm_num]
  norm_num

/-- Growth on multiples at the dilation `F(118)/F(117) < φ`. -/
theorem growth_117 : ∃ N u : ℕ, 1 ≤ N ∧ 1 ≤ u ∧ ∀ n,
    (N + 1) * rothNumberNat (Nat.fib 117 * u * n) ≤ N * rothNumberNat (Nat.fib 118 * u * n) := by
  have h := growth_of_seed 58 ((71 ^ 13 + 1) / 2) (by norm_num) SeedCount.sphere_seed sphere_fits
  rw [show 2 * 58 + 1 = 117 by norm_num, show 2 * 58 + 2 = 118 by norm_num] at h
  exact h

/-- For every real `l > F(118)/F(117)` (a number below `φ` by about `3·10⁻⁴⁹`) there is
`ε > 0` with `(1+ε) R(n) ≤ R(⌊l n⌋)` for all large `n`. -/
theorem roth_growth_below_golden_117 (l : ℝ) (hl : (Nat.fib 118 : ℝ) < l * Nat.fib 117) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (1 + ε) * (rothNumberNat n : ℝ) ≤ rothNumberNat ⌊l * n⌋₊ := by
  obtain ⟨N, u, hN, hu, hg⟩ := growth_117
  have hf : 0 < Nat.fib 117 := Nat.fib_pos.mpr (by norm_num)
  have hQ : 1 ≤ Nat.fib 117 * u := Nat.mul_pos hf hu
  apply eventually_of_multiples (Nat.fib 118 * u) (Nat.fib 117 * u) N hQ hN hg l
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have := mul_lt_mul_of_pos_right hl hu'
  rw [Nat.cast_mul, Nat.cast_mul]
  linarith [this, show l * (Nat.fib 117 : ℝ) * u = l * ((Nat.fib 117 : ℝ) * u) by ring]

theorem fib_ratio_117_lt_golden : (Nat.fib 118 : ℝ) < Real.goldenRatio * Nat.fib 117 := by
  have h := Real.fib_succ_sub_goldenRatio_mul_fib 117
  have hneg : Real.goldenConj ^ 117 < 0 := Odd.pow_neg ⟨58, rfl⟩ Real.goldenConj_neg
  generalize Real.goldenConj ^ 117 = c at h hneg
  generalize hA : ((Nat.fib (117 + 1) : ℕ) : ℝ) = A at h ⊢
  linarith

/-- A dilation below the golden ratio, now within `F(118)/F(117)`, with uniform growth. -/
theorem exists_growth_below_golden_117 : ∃ l : ℝ, l < Real.goldenRatio ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ᶠ n : ℕ in Filter.atTop, (1 + ε) * (rothNumberNat n : ℝ) ≤ rothNumberNat ⌊l * n⌋₊ := by
  have hpos : (0 : ℝ) < Nat.fib 117 := by exact_mod_cast Nat.fib_pos.mpr (by norm_num)
  have hm := mid_aux _ _ _ hpos fib_ratio_117_lt_golden
  exact ⟨_, hm.2, roth_growth_below_golden_117 _ hm.1⟩

end OMA.FibGrowth

/-- Upstream `r 3`: growth at every real dilation above `F(118)/F(117)`, which is below `φ`. -/
theorem OMA.Erdos142Lib.r_three_growth_below_golden_117 (l : ℝ)
    (hl : (Nat.fib 118 : ℝ) < l * Nat.fib 117) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (1 + ε) * (Erdos142.r 3 n : ℝ) ≤ Erdos142.r 3 ⌊l * n⌋₊ := by
  simpa only [OMA.Erdos142Lib.r_three_eq_rothNumberNat] using
    OMA.FibGrowth.roth_growth_below_golden_117 l hl
