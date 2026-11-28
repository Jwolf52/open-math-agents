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
  same for the upstream `Erdos142.r 3` (via `r_three_eq_rothNumberNat`).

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
