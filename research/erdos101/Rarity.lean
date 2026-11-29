import FormalConjectures.ErdosProblems.«101»
open Finset
open scoped Classical
namespace Uq
variable {k : Type*} [Field k] [Infinite k]
open MvPolynomial

lemma ev_aev (F : MvPolynomial (Fin 2) k) (g : Fin 2 → MvPolynomial (Fin 2) k) (v : Fin 2 → k) :
    eval v (aeval g F) = eval (fun i => eval v (g i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma ev_aev1 (F : MvPolynomial (Fin 2) k) (f : Fin 2 → Polynomial k) (t : k) :
    (aeval f F).eval t = eval (fun i => (f i).eval t) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma sub_dvd (l : MvPolynomial (Fin 2) k) (g : Fin 2 → MvPolynomial (Fin 2) k) (h : ∀ i, l ∣ X i - g i)
    (F : MvPolynomial (Fin 2) k) : l ∣ F - aeval g F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have := dvd_add hp hq
    rw [map_add]
    convert this using 1; ring
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    have := dvd_add (dvd_mul_of_dvd_left hp (X i)) (dvd_mul_of_dvd_right (h i) (aeval g p))
    convert this using 1; ring

lemma no_dvd (F l : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (hl : l.totalDegree ≤ 1)
    (v : Fin 2 → k) (hv : eval v l = 0) : ¬ l ∣ F := by
  rintro ⟨q, hq⟩
  rcases hF.isUnit_or_isUnit hq with h | h
  · have := h.map (eval v)
    rw [hv] at this
    exact not_isUnit_zero this
  · have h0 : q.totalDegree = 0 := ((isUnit_iff_totalDegree_of_isReduced).1 h).2
    have := totalDegree_mul l q
    rw [← hq, h0] at this
    omega

lemma no_line1 (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (e m : k) :
    ¬ ∀ t : k, eval ![e + m * t, t] F = 0 := by
  intro h
  set g : Fin 2 → MvPolynomial (Fin 2) k := ![C e + C m * X 1, X 1]
  have h0 : aeval g F = 0 := by
    refine MvPolynomial.funext fun v => ?_
    rw [ev_aev, map_zero, ← h (v 1)]
    congr 2
    ext i; fin_cases i <;> simp [g]
  have hd := sub_dvd (X 0 - g 0) g (by
    intro i; fin_cases i
    · exact dvd_rfl
    · simp [g]) F
  rw [h0, sub_zero] at hd
  refine no_dvd F _ hF h2 ?_ ![e, 0] ?_ hd
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · simp
    · simp only [g, Matrix.cons_val_zero]
      refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine (totalDegree_mul _ _).trans ?_
      simp
  · simp [g]

lemma no_line2 (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (c : k) :
    ¬ ∀ t : k, eval ![t, c] F = 0 := by
  intro h
  set g : Fin 2 → MvPolynomial (Fin 2) k := ![X 0, C c]
  have h0 : aeval g F = 0 := by
    refine MvPolynomial.funext fun v => ?_
    rw [ev_aev, map_zero, ← h (v 0)]
    congr 2
    ext i; fin_cases i <;> simp [g]
  have hd := sub_dvd (X 1 - C c) g (by
    intro i; fin_cases i <;> simp [g]) F
  rw [h0, sub_zero] at hd
  refine no_dvd F _ hF h2 ?_ ![0, c] ?_ hd
  · refine (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
  · simp

/-- point at parameter `c` on the line `ab` -/
def pt (a b : Fin 2 → k) (c : k) : Fin 2 → k := fun i => a i + c * (b i - a i)

lemma no_line (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (a b : Fin 2 → k) (hab : a ≠ b) :
    ¬ ∀ c : k, eval (pt a b c) F = 0 := by
  intro h
  by_cases h1 : b 1 - a 1 = 0
  · have h0 : b 0 - a 0 ≠ 0 := fun h0 => hab (by
      ext i; fin_cases i
      · exact (sub_eq_zero.1 h0).symm
      · exact (sub_eq_zero.1 h1).symm)
    refine no_line2 F hF h2 (a 1) fun t => ?_
    rw [← h ((t - a 0) / (b 0 - a 0))]
    congr 2
    ext i; fin_cases i
    · simp [pt]; field_simp; ring
    · simp [pt, h1]
  · refine no_line1 F hF h2 (a 0 - a 1 * ((b 0 - a 0) / (b 1 - a 1))) ((b 0 - a 0) / (b 1 - a 1)) fun t => ?_
    rw [← h ((t - a 1) / (b 1 - a 1))]
    congr 2
    ext i; fin_cases i
    · simp [pt]; field_simp; ring
    · simp [pt]; field_simp; ring

def det (a b c : Fin 2 → k) : k := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

omit [Infinite k] in
lemma det_pt (a b c : Fin 2 → k) (hab : a ≠ b) (h : det a b c = 0) : ∃ t, c = pt a b t := by
  unfold det at h
  by_cases h0 : b 0 - a 0 = 0
  · have h1 : b 1 - a 1 ≠ 0 := fun h1 => hab (by
      ext i; fin_cases i
      · exact (sub_eq_zero.1 h0).symm
      · exact (sub_eq_zero.1 h1).symm)
    rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
    have hc := (mul_eq_zero.1 h).resolve_left h1
    refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
    ext i; fin_cases i
    · simp [pt, h0]; exact sub_eq_zero.1 hc
    · simp [pt]; field_simp; ring
  · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i; fin_cases i
    · simp [pt]; field_simp; ring
    · simp [pt]; field_simp; linear_combination h

lemma line_finite (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (a b : Fin 2 → k) (hab : a ≠ b) :
    {c : Fin 2 → k | det a b c = 0 ∧ eval c F = 0}.Finite := by
  set f : Fin 2 → Polynomial k := fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i - a i)
  have fe : ∀ t, (fun i => (f i).eval t) = pt a b t := fun t => by ext i; simp [f, pt]
  have h0 : aeval f F ≠ 0 := fun h => no_line F hF h2 a b hab fun c => by
    rw [← fe, ← ev_aev1, h, Polynomial.eval_zero]
  refine ((Polynomial.finite_setOf_isRoot h0).image (pt a b)).subset ?_
  rintro c ⟨hc, hc'⟩
  obtain ⟨t, rfl⟩ := det_pt a b c hab hc
  refine ⟨t, ?_, rfl⟩
  change (aeval f F).eval t = 0
  rw [ev_aev1, fe]; exact hc'

/-! weak Bezout (after Salofe's proof of R1.H2.R1.H1.R3.H1) -/
lemma ev_split (f : MvPolynomial (Fin 2) k) (v : Fin 2 → k) :
    eval v f = eval (fun _ : Fin 1 => v 1) (Polynomial.eval (C (v 0)) (finSuccEquiv k 1 f)) := by
  rw [eval_polynomial_eval_finSuccEquiv]
  have hv : (Fin.cases (eval (fun _ : Fin 1 => v 1) (C (v 0))) (fun _ : Fin 1 => v 1) : Fin 2 → k) = v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · fin_cases j
      rfl
  rw [hv]

lemma bez (Fp Pp : Polynomial (MvPolynomial (Fin 1) k)) (hirr : Irreducible Fp) (hnd : ¬ Fp ∣ Pp) :
    ∃ r : MvPolynomial (Fin 1) k, r ≠ 0 ∧ ∃ a b, Fp * a + Pp * b = Polynomial.C r := by
  by_cases hdeg : Fp.natDegree = 0
  · refine ⟨Fp.coeff 0, ?_, 1, 0, ?_⟩
    · intro h0
      apply hirr.ne_zero
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_zero]
    · rw [mul_one, mul_zero, add_zero]
      exact Polynomial.eq_C_of_natDegree_eq_zero hdeg
  · let K := FractionRing (MvPolynomial (Fin 1) k)
    let φ := algebraMap (MvPolynomial (Fin 1) k) K
    have hinj : Function.Injective φ := IsFractionRing.injective _ K
    have hprim : Fp.IsPrimitive := hirr.isPrimitive hdeg
    have hirrK : Irreducible (Fp.map φ) := (hprim.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hirr
    have hndK : ¬ (Fp.map φ ∣ Pp.map φ) := fun h => hnd ((hprim.dvd_iff_fraction_map_dvd_fraction_map K).mpr h)
    have hcop : IsCoprime (Fp.map φ) (Pp.map φ) := hirrK.coprime_iff_not_dvd.mpr hndK
    have hresK := Polynomial.resultant_ne_zero _ _ hcop
    simp only [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.resultant_map_map] at hresK
    refine ⟨Polynomial.resultant Fp Pp, fun h => hresK (by rw [h, map_zero]), ?_⟩
    obtain ⟨a, b, -, -, hab⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant Fp Pp le_rfl le_rfl (Or.inl hdeg)
    exact ⟨a, b, hab⟩

lemma ord_finite (F P : MvPolynomial (Fin 2) k) (hF : Irreducible F) (hnd : ¬ F ∣ P) :
    {t : k | ∃ v : Fin 2 → k, v 1 = t ∧ eval v F = 0 ∧ eval v P = 0}.Finite := by
  obtain ⟨r, hr, a, b, hab⟩ := bez (finSuccEquiv k 1 F) (finSuccEquiv k 1 P)
    ((MulEquiv.irreducible_iff (finSuccEquiv k 1)).mpr hF)
    (fun h => hnd ((map_dvd_iff (finSuccEquiv k 1)).mp h))
  have hr' : aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial k)) r ≠ 0 := fun h => hr (by
    refine MvPolynomial.funext fun v => ?_
    have := congrArg (Polynomial.eval (v 0)) h
    rw [Polynomial.eval_zero] at this
    rw [map_zero, ← this]
    have e : ∀ r : MvPolynomial (Fin 1) k, (aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial k)) r).eval (v 0) = eval v r := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => fin_cases i; simp [hp]
    exact (e r).symm)
  refine (Polynomial.finite_setOf_isRoot hr').subset ?_
  rintro t ⟨v, rfl, h1, h2⟩
  have e : ∀ r : MvPolynomial (Fin 1) k, (aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial k)) r).eval (v 1) = eval (fun _ => v 1) r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  change Polynomial.eval _ _ = 0
  rw [e]
  have key := congrArg (fun z => eval (fun _ : Fin 1 => v 1) (Polynomial.eval (C (v 0)) z)) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, map_add, map_mul] at key
  rw [← ev_split F v, ← ev_split P v, h1, h2, zero_mul, zero_mul, add_zero] at key
  exact key.symm

lemma weak_bezout (F P : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (hnd : ¬ F ∣ P) :
    {v : Fin 2 → k | eval v F = 0 ∧ eval v P = 0}.Finite := by
  have hfin := ord_finite F P hF hnd
  refine (hfin.biUnion (t := fun t => {c : Fin 2 → k | det ![0, t] ![1, t] c = 0 ∧ eval c F = 0}) fun t _ =>
    line_finite F hF h2 _ _ (fun h => by have := congrFun h 0; simp at this)).subset ?_
  rintro v ⟨h1, h3⟩
  refine Set.mem_biUnion (x := v 1) ⟨v, rfl, h1, h3⟩ ⟨?_, h1⟩
  simp [det]

/-- primes attached to infinite families -/
lemma prime_exists {σ : Type*} [Finite σ] (t : ℕ → σ → k) : ∃ (J : Set ℕ) (P : Ideal (MvPolynomial σ k)), J.Infinite ∧ P.IsPrime ∧
    (∀ f, f ∈ P ↔ ∀ j ∈ J, eval (t j) f = 0) ∧ ∀ f, (J ∩ {j | eval (t j) f = 0}).Infinite → f ∈ P := by
  let I : Set ℕ → Ideal (MvPolynomial σ k) := fun J =>
    { carrier := {f | ∀ j ∈ J, eval (t j) f = 0}
      add_mem' := fun ha hb j hj => by rw [map_add, ha j hj, hb j hj, add_zero]
      zero_mem' := fun j _ => map_zero _
      smul_mem' := fun c f hf j hj => by rw [smul_eq_mul, map_mul, hf j hj, mul_zero] }
  have hI : ∀ J f, f ∈ I J ↔ ∀ j ∈ J, eval (t j) f = 0 := fun J f => Iff.rfl
  have hne : {Q | ∃ J : Set ℕ, J.Infinite ∧ I J = Q}.Nonempty := ⟨_, Set.univ, Set.infinite_univ, rfl⟩
  obtain ⟨P, ⟨J, hJ, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian (MvPolynomial σ k) (MvPolynomial σ k)) _ hne
  have big : ∀ f, (J ∩ {j | eval (t j) f = 0}).Infinite → f ∈ I J := by
    intro f hf
    have hle : I J ≤ I (J ∩ {j | eval (t j) f = 0}) := fun g hg j hj => hg j hj.1
    have : ¬ I J < I (J ∩ {j | eval (t j) f = 0}) := hmax _ ⟨_, hf, rfl⟩
    have heq : I J = I (J ∩ {j | eval (t j) f = 0}) := by
      by_contra hne'
      exact this (lt_of_le_of_ne hle hne')
    rw [heq]
    exact fun j hj => hj.2
  refine ⟨J, I J, hJ, ⟨?_, ?_⟩, hI J, big⟩
  · intro h
    have h1 : (1 : MvPolynomial σ k) ∈ I J := h ▸ Submodule.mem_top
    obtain ⟨j, hj⟩ := hJ.nonempty
    have := h1 j hj
    simp at this
  · intro f g hfg
    by_contra hc
    push Not at hc
    have h1 : (J ∩ {j | eval (t j) f = 0}).Finite := by
      by_contra h; exact hc.1 (big f h)
    have h2 : (J ∩ {j | eval (t j) g = 0}).Finite := by
      by_contra h; exact hc.2 (big g h)
    refine hJ ((h1.union h2).subset fun j hj => ?_)
    have := hfg j hj
    rw [map_mul, mul_eq_zero] at this
    exact this.imp (fun h => ⟨hj, h⟩) fun h => ⟨hj, h⟩


abbrev Sg := Fin 4 × Fin 2
/-- the polynomial `ρ` in the `m`-th point -/
noncomputable def at' (m : Fin 4) (ρ : MvPolynomial (Fin 2) k) : MvPolynomial Sg k := rename (fun i => (m, i)) ρ
/-- value of `F` at parameter `c` on the line through `a` and the `m`-th point -/
noncomputable def lnF (F : MvPolynomial (Fin 2) k) (a : Fin 2 → k) (m : Fin 4) (c : k) : MvPolynomial Sg k :=
  aeval (fun i => C (a i) + C c * (X (m, i) - C (a i))) F
/-- determinant polynomial of a fixed point and the `m`-th and `n`-th points -/
noncomputable def dtP (a : Fin 2 → k) (m n : Fin 4) : MvPolynomial Sg k :=
  (X (m, 0) - C (a 0)) * (X (n, 1) - C (a 1)) - (X (m, 1) - C (a 1)) * (X (n, 0) - C (a 0))

set_option maxHeartbeats 1000000 in
omit [Infinite k] in
/-- one algebraic step along a line -/
lemma alg_step {L : Type*} [Field L] [Algebra k L] (F : MvPolynomial (Fin 2) k) (R : Subalgebra k L)
    (a b g : Fin 2 → L) (ha : ∀ i, IsAlgebraic R (a i)) (hb : ∀ i, IsAlgebraic R (b i)) (hab : a ≠ b)
    (hdet : det a b g = 0) (hg : aeval g F = 0) (c : k) (hc : aeval (pt a b (algebraMap k L c)) F ≠ 0) :
    ∀ i, IsAlgebraic R (g i) := by
  obtain ⟨τ, rfl⟩ := det_pt a b g hab hdet
  let S := Subalgebra.algebraicClosure R L
  have hS : Algebra.IsAlgebraic R S := ⟨fun s => by
    have : IsAlgebraic R (s : L) := s.2
    obtain ⟨p, hp, hp'⟩ := this
    refine ⟨p, hp, Subtype.ext ?_⟩
    have e : ((Polynomial.aeval s p : S) : L) = Polynomial.aeval (s : L) p := (Polynomial.aeval_algHom_apply S.val s p).symm
    rw [e, hp']; rfl⟩
  let a' : Fin 2 → S := fun i => ⟨a i, ha i⟩
  let b' : Fin 2 → S := fun i => ⟨b i, hb i⟩
  let κ : k →+* S := (algebraMap R S).comp (algebraMap k R)
  let Φ : Polynomial S := eval₂Hom (Polynomial.C.comp κ) (fun i => Polynomial.C (a' i) + Polynomial.X * Polynomial.C (b' i - a' i)) F
  have hΦ : ∀ t : L, Polynomial.aeval t Φ = aeval (pt a b t) F := by
    intro t
    have : ((Polynomial.aeval t : Polynomial S →ₐ[S] L) : Polynomial S →+* L).comp
        (eval₂Hom (Polynomial.C.comp κ) (fun i => Polynomial.C (a' i) + Polynomial.X * Polynomial.C (b' i - a' i)))
        = (aeval (pt a b t) : MvPolynomial (Fin 2) k →ₐ[k] L).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp [κ]
      · simp [pt, a', b']
    exact congrArg (fun φ : MvPolynomial (Fin 2) k →+* L => φ F) this
  have hΦ0 : Φ ≠ 0 := fun h => hc (by rw [← hΦ, h, map_zero])
  have hτS : IsAlgebraic S τ := ⟨Φ, hΦ0, by rw [hΦ]; exact hg⟩
  have hτ : IsAlgebraic R τ := hτS.restrictScalars R
  intro i
  exact (ha i).add (hτ.mul ((hb i).sub (ha i)))

omit [Infinite k] in
lemma incomp (F : MvPolynomial (Fin 2) k) (y y' w : Fin 2 → k) (Q P : Ideal (MvPolynomial Sg k)) (hQ : Q.IsPrime) (hQP : Q ≤ P)
    (hF : ∀ m, at' m F ∈ Q) (h1 : dtP y 0 1 ∈ Q) (h2 : dtP y' 0 2 ∈ Q) (h3 : dtP w 1 3 ∈ Q)
    (n1 : ∃ c, lnF F y 0 c ∉ Q) (n2 : ∃ c, lnF F y' 0 c ∉ Q) (n3 : ∃ c, lnF F w 1 c ∉ Q)
    (d1 : ∃ i, (X (0, i) - C (y i) : MvPolynomial Sg k) ∉ Q) (d2 : ∃ i, (X (0, i) - C (y' i) : MvPolynomial Sg k) ∉ Q)
    (d3 : ∃ i, (X (1, i) - C (w i) : MvPolynomial Sg k) ∉ Q)
    (hz : ∀ ρ, at' 0 ρ ∈ P → F ∣ ρ) : P ≤ Q := by
  intro f hf
  by_contra hfQ
  let L := FractionRing (MvPolynomial Sg k ⧸ Q)
  let π : MvPolynomial Sg k →ₐ[k] L := (IsScalarTower.toAlgHom k (MvPolynomial Sg k ⧸ Q) L).comp (Ideal.Quotient.mkₐ k Q)
  have hπ : ∀ f, π f = 0 ↔ f ∈ Q := by
    intro f
    change algebraMap (MvPolynomial Sg k ⧸ Q) L (Ideal.Quotient.mk Q f) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ L), Ideal.Quotient.eq_zero_iff_mem]
  let x : Fin 4 → Fin 2 → L := fun m i => π (X (m, i))
  have hC : ∀ c : k, π (C c) = algebraMap k L c := fun c => π.commutes c
  have hat : ∀ m ρ, π (at' m ρ) = aeval (x m) ρ := by
    intro m ρ
    have : π.comp (rename (fun i => ((m, i) : Sg))) = aeval (x m) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      simp [x]
    exact congrArg (fun φ : MvPolynomial (Fin 2) k →ₐ[k] L => φ ρ) this
  have hln : ∀ (a : Fin 2 → k) (m : Fin 4) (c : k), π (lnF F a m c) = aeval (pt (fun i => algebraMap k L (a i)) (x m) (algebraMap k L c)) F := by
    intro a m c
    have : π.comp (aeval (fun i => C (a i) + C c * (X (m, i) - C (a i))) : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial Sg k)
        = aeval (pt (fun i => algebraMap k L (a i)) (x m) (algebraMap k L c)) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      simp [x, pt, hC]
    exact congrArg (fun φ : MvPolynomial (Fin 2) k →ₐ[k] L => φ F) this
  have hdt : ∀ (a : Fin 2 → k) (m n : Fin 4), π (dtP a m n) = det (fun i => algebraMap k L (a i)) (x m) (x n) := by
    intro a m n
    simp [dtP, det, x, hC]
  have hne : ∀ (a : Fin 2 → k) (m : Fin 4), (∃ i, (X (m, i) - C (a i) : MvPolynomial Sg k) ∉ Q) → (fun i => algebraMap k L (a i)) ≠ x m := by
    rintro a m ⟨i, hi⟩ h
    apply hi
    rw [← hπ, map_sub, hC]
    have := congrFun h i
    rw [this]; exact sub_self _
  let R : Subalgebra k L := (aeval (x 0) : MvPolynomial (Fin 2) k →ₐ[k] L).range
  have hconst : ∀ a : k, IsAlgebraic R (algebraMap k L a) := fun a => by
    have := isAlgebraic_algebraMap (R := R) (A := L) (algebraMap k R a)
    exact this
  have a0 : ∀ i, IsAlgebraic R (x 0 i) := fun i => by
    have := isAlgebraic_algebraMap (R := R) (A := L) ⟨x 0 i, ⟨X i, by simp⟩⟩
    exact this
  have step : ∀ (a : Fin 2 → k) (m n : Fin 4), (∀ i, IsAlgebraic R (x m i)) → (∃ i, (X (m, i) - C (a i) : MvPolynomial Sg k) ∉ Q) →
      dtP a m n ∈ Q → (∃ c, lnF F a m c ∉ Q) → ∀ i, IsAlgebraic R (x n i) := by
    intro a m n hm hd hdet hl
    obtain ⟨c, hc⟩ := hl
    refine alg_step F R (fun i => algebraMap k L (a i)) (x m) (x n) (fun i => hconst _) hm (hne a m hd) ?_ ?_ c ?_
    · rw [← hdt, hπ]; exact hdet
    · rw [← hat, hπ]; exact hF n
    · rw [← hln, Ne, hπ]; exact hc
  have a1 := step y 0 1 a0 d1 h1 n1
  have a2 := step y' 0 2 a0 d2 h2 n2
  have a3 := step w 1 3 a1 d3 h3 n3
  have aall : ∀ m i, IsAlgebraic R (x m i) := by
    intro m; fin_cases m
    · exact a0
    · exact a1
    · exact a2
    · exact a3
  have aP : ∀ g, IsAlgebraic R (π g) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a => rw [hC]; exact hconst a
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul]; exact hp.mul (aall i.1 i.2)
  have hf0 : π f ≠ 0 := fun h => hfQ ((hπ f).1 h)
  obtain ⟨q, hq0, hq⟩ := (aP f).exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero hf0)
  have hlift : ∀ i, ∃ ρ : MvPolynomial (Fin 2) k, aeval (x 0) ρ = ((q.coeff i : R) : L) := fun i => (q.coeff i).2
  choose ρ hρ using hlift
  let G : MvPolynomial Sg k := ∑ i ∈ Finset.range (q.natDegree + 1), at' 0 (ρ i) * f ^ i
  have hG : G ∈ Q := by
    rw [← hπ, map_sum, ← hq, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, hat, hρ]
    rfl
  have hGP : G ∈ P := hQP hG
  have h0P : at' 0 (ρ 0) ∈ P := by
    have e : G = (∑ i ∈ Finset.range q.natDegree, at' 0 (ρ (i + 1)) * f ^ i) * f + at' 0 (ρ 0) := by
      simp only [G]
      rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e] at hGP
    exact (Ideal.add_mem_iff_right P (Ideal.mul_mem_left P _ hf)).1 hGP
  obtain ⟨η, hη⟩ := hz _ h0P
  apply hq0
  apply Subtype.ext
  rw [← hρ 0, hη, map_mul, ← hat, (hπ _).2 (hF 0), zero_mul]
  rfl

/-- tuple of four points -/
def tup (z p q z' : Fin 2 → k) : Sg → k := fun s => (![z, p, q, z'] s.1) s.2

omit [Infinite k] in
lemma ev_at (t : Sg → k) (m : Fin 4) (ρ : MvPolynomial (Fin 2) k) : eval t (at' m ρ) = eval (fun i => t (m, i)) ρ := by
  rw [at', eval_rename]; rfl

omit [Infinite k] in
lemma ev_ln (t : Sg → k) (F : MvPolynomial (Fin 2) k) (a : Fin 2 → k) (m : Fin 4) (c : k) :
    eval t (lnF F a m c) = eval (pt a (fun i => t (m, i)) c) F := by
  have : (eval t).comp (aeval (fun i => C (a i) + C c * (X (m, i) - C (a i))) : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial Sg k).toRingHom
      = eval (pt a (fun i => t (m, i)) c) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · simp [pt]
  exact congrArg (fun φ : MvPolynomial (Fin 2) k →+* k => φ F) this

omit [Infinite k] in
lemma ev_dt (t : Sg → k) (a : Fin 2 → k) (m n : Fin 4) : eval t (dtP a m n) = det a (fun i => t (m, i)) (fun i => t (n, i)) := by
  simp [dtP, det]

/-- the closing conditions -/
structure Cl (F : MvPolynomial (Fin 2) k) (y y' w w' z p q z' : Fin 2 → k) : Prop where
  Fz : eval z F = 0
  Fp : eval p F = 0
  Fq : eval q F = 0
  Fz' : eval z' F = 0
  d1 : det y z p = 0
  d2 : det y' z q = 0
  d3 : det w p z' = 0
  d4 : det z' q w' = 0
  zy : z ≠ y
  zy' : z ≠ y'
  py : p ≠ y
  pw : p ≠ w
  z'w : z' ≠ w
  z'q : z' ≠ q

omit [Infinite k] in
lemma det_swap (a b c : Fin 2 → k) : det a c b = - det a b c := by unfold det; ring

omit [Infinite k] in
lemma coll (z q a b : Fin 2 → k) (hzq : z ≠ q) (h1 : det z q a = 0) (h2 : det z q b = 0) : det a b z = 0 := by
  obtain ⟨s, rfl⟩ := det_pt z q a hzq h1
  obtain ⟨t, rfl⟩ := det_pt z q b hzq h2
  simp only [det, pt]; ring

/-- a family of closing tuples with infinitely many `(p,q)` has infinitely many of each vertex -/
lemma inf_fib (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (y y' w w' : Fin 2 → k)
    (z p q z' : ℕ → Fin 2 → k) (J : Set ℕ) (hJ : J.Infinite) (h : ∀ j ∈ J, Cl F y y' w w' (z j) (p j) (q j) (z' j))
    (inj : Function.Injective fun j => (p j, q j)) :
    (∀ c, (J ∩ {j | z j = c}).Finite) ∧ (∀ c, (J ∩ {j | p j = c}).Finite) ∧ (∀ c, (J ∩ {j | z' j = c}).Finite) := by
  have hz : ∀ c, (J ∩ {j | z j = c}).Finite := by
    intro c
    by_cases hc : c = y ∨ c = y'
    · refine Set.Finite.subset Set.finite_empty fun j hj => ?_
      rcases hc with rfl | rfl
      · exact (h j hj.1).zy hj.2
      · exact (h j hj.1).zy' hj.2
    · push Not at hc
      have fin := (line_finite F hF h2 y c hc.1.symm).prod (line_finite F hF h2 y' c hc.2.symm)
      refine Set.Finite.of_finite_image (f := fun j => (p j, q j)) (fin.subset ?_) inj.injOn
      rintro _ ⟨j, ⟨hj, hjc⟩, rfl⟩
      have hjc : z j = c := hjc
      have := h j hj
      exact ⟨⟨hjc ▸ this.d1, this.Fp⟩, ⟨hjc ▸ this.d2, this.Fq⟩⟩
  have hp : ∀ c, (J ∩ {j | p j = c}).Finite := by
    intro c
    by_cases hc : c = y
    · refine Set.Finite.subset Set.finite_empty fun j hj => ?_
      exact (h j hj.1).py (hj.2.trans hc)
    · refine ((line_finite F hF h2 y c (Ne.symm hc)).biUnion (t := fun a => J ∩ {j | z j = a}) fun a _ => hz a).subset ?_
      rintro j ⟨hj, hjc⟩
      have hjc : p j = c := hjc
      refine Set.mem_biUnion (x := z j) ⟨?_, (h j hj).Fz⟩ ⟨hj, rfl⟩
      rw [← hjc, det_swap, (h j hj).d1, neg_zero]
  refine ⟨hz, hp, fun c => ?_⟩
  by_cases hc : c = w
  · refine Set.Finite.subset Set.finite_empty fun j hj => ?_
    exact (h j hj.1).z'w (hj.2.trans hc)
  · refine ((line_finite F hF h2 w c (Ne.symm hc)).biUnion (t := fun a => J ∩ {j | p j = a}) fun a _ => hp a).subset ?_
    rintro j ⟨hj, hjc⟩
    have hjc : z' j = c := hjc
    refine Set.mem_biUnion (x := p j) ⟨?_, (h j hj).Fp⟩ ⟨hj, rfl⟩
    rw [← hjc, det_swap, (h j hj).d3, neg_zero]

theorem uniq_field (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (y y' w : Fin 2 → k)
    (w' : ℕ → Fin 2 → k) (hw' : Function.Injective w') (z p q z' : ℕ → ℕ → Fin 2 → k)
    (h : ∀ i j, Cl F y y' w (w' i) (z i j) (p i j) (q i j) (z' i j))
    (inj : ∀ i, Function.Injective fun j => (p i j, q i j)) : False := by
  let T : ℕ → ℕ → Sg → k := fun i j => tup (z i j) (p i j) (q i j) (z' i j)
  have T0 : ∀ i j, (fun a => T i j (0, a)) = z i j := fun _ _ => rfl
  have T1 : ∀ i j, (fun a => T i j (1, a)) = p i j := fun _ _ => rfl
  have T2 : ∀ i j, (fun a => T i j (2, a)) = q i j := fun _ _ => rfl
  have T3 : ∀ i j, (fun a => T i j (3, a)) = z' i j := fun _ _ => rfl
  choose J P hJ hPp hP hbig using fun i => prime_exists (T i)
  have fib := fun i => inf_fib F hF h2 y y' w (w' i) (z i) (p i) (q i) (z' i) (J i) (hJ i) (fun j _ => h i j) (inj i)
  -- traces on the z coordinate
  have inf_of : ∀ i (g : ℕ → Fin 2 → k), (∀ c, (J i ∩ {j | g j = c}).Finite) → (g '' (J i)).Infinite := by
    intro i g hg hfin
    refine hJ i ((hfin.biUnion (t := fun c => J i ∩ {j | g j = c}) fun c _ => hg c).subset fun j hj => ?_)
    exact Set.mem_biUnion (x := g j) ⟨j, hj, rfl⟩ ⟨hj, rfl⟩
  have hFm : ∀ i m, at' m F ∈ P i := by
    intro i m
    rw [hP]
    intro j _
    rw [ev_at]
    fin_cases m
    · exact (h i j).Fz
    · exact (h i j).Fp
    · exact (h i j).Fq
    · exact (h i j).Fz'
  have hz : ∀ i ρ, at' 0 ρ ∈ P i → F ∣ ρ := by
    intro i ρ hρ
    by_contra hnd
    refine inf_of i (z i) (fib i).1 ((weak_bezout F ρ hF h2 hnd).subset ?_)
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨(h i j).Fz, ?_⟩
    have := (hP i _).1 hρ j hj
    rwa [ev_at] at this
  have e1 : ∀ i, dtP y 0 1 ∈ P i := fun i => (hP i _).2 fun j _ => by rw [ev_dt]; exact (h i j).d1
  have e2 : ∀ i, dtP y' 0 2 ∈ P i := fun i => (hP i _).2 fun j _ => by rw [ev_dt]; exact (h i j).d2
  have e3 : ∀ i, dtP w 1 3 ∈ P i := fun i => (hP i _).2 fun j _ => by rw [ev_dt]; exact (h i j).d3
  have nl : ∀ i (a : Fin 2 → k) (m : Fin 4) (g : ℕ → Fin 2 → k), (∀ j, (fun s => T i j (m, s)) = g j) → (∀ j, g j ≠ a) →
      ∃ c, lnF F a m c ∉ P i := by
    intro i a m g hg hne
    by_contra hc
    push Not at hc
    obtain ⟨j, hj⟩ := (hJ i).nonempty
    refine no_line F hF h2 a (g j) (hne j).symm fun c => ?_
    have := (hP i _).1 (hc c) j hj
    rwa [ev_ln, hg] at this
  have nd : ∀ i (a : Fin 2 → k) (m : Fin 4) (g : ℕ → Fin 2 → k), (∀ j, (fun s => T i j (m, s)) = g j) → (∀ j, g j ≠ a) →
      ∃ s, (X (m, s) - C (a s) : MvPolynomial Sg k) ∉ P i := by
    intro i a m g hg hne
    by_contra hc
    push Not at hc
    obtain ⟨j, hj⟩ := (hJ i).nonempty
    refine hne j ?_
    ext s
    have := (hP i _).1 (hc s) j hj
    simp only [map_sub, eval_X, eval_C] at this
    rw [← hg j]
    exact sub_eq_zero.1 this
  -- minimal primes
  let I : Ideal (MvPolynomial Sg k) := ⨅ i, P i
  have hmin : ∀ i, P i ∈ I.minimalPrimes := by
    intro i
    have := hPp i
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le (I := I) (J := P i) (iInf_le _ i)
    have hIQ : I ≤ Q := hQ.1.2
    have mem : ∀ f, (∀ i, f ∈ P i) → f ∈ Q := fun f hf => hIQ (by simp only [I, Submodule.mem_iInf]; exact hf)
    obtain ⟨c1, hc1⟩ := nl i y 0 (z i) (T0 i) (fun j => (h i j).zy)
    obtain ⟨c2, hc2⟩ := nl i y' 0 (z i) (T0 i) (fun j => (h i j).zy')
    obtain ⟨c3, hc3⟩ := nl i w 1 (p i) (T1 i) (fun j => (h i j).pw)
    obtain ⟨s1, hs1⟩ := nd i y 0 (z i) (T0 i) (fun j => (h i j).zy)
    obtain ⟨s2, hs2⟩ := nd i y' 0 (z i) (T0 i) (fun j => (h i j).zy')
    obtain ⟨s3, hs3⟩ := nd i w 1 (p i) (T1 i) (fun j => (h i j).pw)
    have hle := incomp F y y' w Q (P i) hQ.1.1 hQP (fun m => mem _ fun i => hFm i m) (mem _ e1) (mem _ e2) (mem _ e3)
      ⟨c1, fun hh => hc1 (hQP hh)⟩ ⟨c2, fun hh => hc2 (hQP hh)⟩ ⟨c3, fun hh => hc3 (hQP hh)⟩
      ⟨s1, fun hh => hs1 (hQP hh)⟩ ⟨s2, fun hh => hs2 (hQP hh)⟩ ⟨s3, fun hh => hs3 (hQP hh)⟩ (hz i)
    rw [le_antisymm hle hQP]
    exact hQ
  have hfin : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  obtain ⟨a, b, hab, hPab⟩ : ∃ a b, a ≠ b ∧ P a = P b := by
    obtain ⟨a, _, b, _, hab, he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := P) (fun i _ => hmin i) hfin
    exact ⟨a, b, hab, he⟩
  -- the polynomial det z' q w'
  have d4 : ∀ i j, j ∈ J a → det (z' a j) (q a j) (w' i) = 0 ∨ (i ≠ a ∧ i ≠ b) := by
    intro i j hj
    by_cases hi : i = a ∨ i = b
    · left
      let D4 : MvPolynomial Sg k := (X (2, 0) - X (3, 0)) * (C (w' i 1) - X (3, 1)) - (X (2, 1) - X (3, 1)) * (C (w' i 0) - X (3, 0))
      have hD : ∀ l m, eval (T l m) D4 = det (z' l m) (q l m) (w' i) := by
        intro l m
        simp [D4, det, T, tup]
      have hD4 : D4 ∈ P i := (hP i _).2 fun m _ => by rw [hD]; exact (h i m).d4
      have hDa : D4 ∈ P a := by
        rcases hi with rfl | rfl
        · exact hD4
        · rw [hPab]; exact hD4
      rw [← hD]
      exact (hP a _).1 hDa j hj
    · push Not at hi
      exact Or.inr hi
  refine inf_of a (z' a) (fib a).2.2 ((line_finite F hF h2 (w' a) (w' b) (hw'.ne hab)).subset ?_)
  rintro _ ⟨j, hj, rfl⟩
  refine ⟨?_, (h a j).Fz'⟩
  have c1 := (d4 a j hj).resolve_right fun hh => hh.1 rfl
  have c2 := (d4 b j hj).resolve_right fun hh => hh.2 rfl
  exact coll (z' a j) (q a j) (w' a) (w' b) (h a j).z'q c1 c2

/-! ### Ultraproduct -/
noncomputable abbrev UF : Ultrafilter ℕ := Filter.hyperfilter ℕ
abbrev K : Type := Filter.Germ (UF : Filter ℕ) ℝ

instance : Infinite K := Infinite.of_injective (fun r : ℝ => ((r : ℝ) : K)) fun _ _ h => Filter.Germ.const_inj.1 h

noncomputable def cc : (ℕ → ℝ) →+* K := Filter.Germ.coeRingHom (UF : Filter ℕ)

lemma cc_eq (f g : ℕ → ℝ) : cc f = cc g ↔ ∀ᶠ M in (UF : Filter ℕ), f M = g M := Filter.Germ.coe_eq

lemma cc_zero (f : ℕ → ℝ) : cc f = 0 ↔ ∀ᶠ M in (UF : Filter ℕ), f M = 0 := by
  rw [← map_zero cc, cc_eq]; rfl

lemma cc_surj : Function.Surjective cc := fun x => Filter.Germ.inductionOn x fun f => ⟨f, rfl⟩

/-- germ of a sequence of points -/
noncomputable def gp (x : ℕ → Fin 2 → ℝ) : Fin 2 → K := fun i => cc fun M => x M i

lemma gp_eq (x y : ℕ → Fin 2 → ℝ) : gp x = gp y ↔ ∀ᶠ M in (UF : Filter ℕ), x M = y M := by
  constructor
  · intro h
    have h0 := (cc_eq _ _).1 (congrFun h 0)
    have h1 := (cc_eq _ _).1 (congrFun h 1)
    filter_upwards [h0, h1] with M a b
    ext i; fin_cases i
    · exact a
    · exact b
  · intro h
    ext i
    refine (cc_eq _ _).2 ?_
    filter_upwards [h] with M a
    rw [a]

lemma gp_ne (x y : ℕ → Fin 2 → ℝ) (h : ∀ᶠ M in (UF : Filter ℕ), x M ≠ y M) : gp x ≠ gp y := by
  intro he
  obtain ⟨M, h1, h2⟩ := (h.and ((gp_eq x y).1 he)).exists
  exact h1 h2

/-- specialization at an index -/
noncomputable def sp (M : ℕ) : MvPolynomial (Fin 2) (ℕ → ℝ) →+* MvPolynomial (Fin 2) ℝ := MvPolynomial.map (Pi.evalRingHom (fun _ => ℝ) M)

lemma map_zero_iff (D : MvPolynomial (Fin 2) (ℕ → ℝ)) (h : MvPolynomial.map cc D = 0) : ∀ᶠ M in (UF : Filter ℕ), sp M D = 0 := by
  have : ∀ᶠ M in (UF : Filter ℕ), ∀ m ∈ D.support, coeff m D M = 0 := by
    rw [Filter.eventually_all_finset]
    intro m _
    have := congrArg (coeff m) h
    rw [coeff_map, coeff_zero] at this
    exact (cc_zero _).1 this
  filter_upwards [this] with M hM
  ext m
  rw [sp, coeff_map, coeff_zero]
  by_cases hm : m ∈ D.support
  · exact hM m hm
  · rw [notMem_support_iff.1 hm, map_zero]

lemma eval_gp (D : MvPolynomial (Fin 2) (ℕ → ℝ)) (x : ℕ → Fin 2 → ℝ) :
    eval (gp x) (MvPolynomial.map cc D) = cc fun M => eval (x M) (sp M D) := by
  induction D using MvPolynomial.induction_on with
  | C a => simp [sp]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← map_add]
    congr 1
    ext M
    simp [sp]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_X, eval_X, gp, ← map_mul]
    congr 1
    ext M
    simp [sp]

lemma det_gp (a b c : ℕ → Fin 2 → ℝ) : det (gp a) (gp b) (gp c) = cc fun M => det (a M) (b M) (c M) := by
  simp only [det, gp, ← map_sub, ← map_mul]
  rfl

/-- a sequence of polynomials of bounded degree -/
noncomputable def lft (d : ℕ) (F : ℕ → MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) (ℕ → ℝ) :=
  ∑ m ∈ Finset.Icc (0 : Fin 2 →₀ ℕ) (Finsupp.equivFunOnFinite.symm fun _ => d), monomial m fun M => coeff m (F M)

lemma sp_lft (d : ℕ) (F : ℕ → MvPolynomial (Fin 2) ℝ) (M : ℕ) (h : (F M).totalDegree ≤ d) : sp M (lft d F) = F M := by
  ext m
  rw [lft, map_sum, coeff_sum]
  simp only [sp, map_monomial, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · symm
    rw [← notMem_support_iff]
    intro hs
    refine hm (Finset.mem_Icc.2 ⟨zero_le, fun i => ?_⟩)
    exact (le_degreeOf_of_mem_support i hs).trans ((degreeOf_le_totalDegree _ i).trans h)

lemma irr_germ (d : ℕ) (F : ℕ → MvPolynomial (Fin 2) ℝ) (hF : ∀ M, Irreducible (F M)) (h2 : ∀ M, 2 ≤ (F M).totalDegree)
    (hd : ∀ M, (F M).totalDegree ≤ d) :
    Irreducible (MvPolynomial.map cc (lft d F)) ∧ 2 ≤ (MvPolynomial.map cc (lft d F)).totalDegree := by
  set Fs := MvPolynomial.map cc (lft d F)
  have hsp : ∀ M, sp M (lft d F) = F M := fun M => sp_lft d F M (hd M)
  have hdeg : 2 ≤ Fs.totalDegree := by
    by_contra hlt
    push Not at hlt
    have hc : ∀ m ∈ (lft d F).support, 2 ≤ m.sum (fun _ e => e) → ∀ᶠ M in (UF : Filter ℕ), coeff m (lft d F) M = 0 := by
      intro m _ hm
      have : coeff m Fs = 0 := by
        rw [← notMem_support_iff]
        intro hs
        have := le_totalDegree hs
        omega
      rw [coeff_map] at this
      exact (cc_zero _).1 this
    have hc' : ∀ᶠ M in (UF : Filter ℕ), ∀ m ∈ (lft d F).support, 2 ≤ m.sum (fun _ e => e) → coeff m (lft d F) M = 0 := by
      rw [Filter.eventually_all_finset]
      intro m hm
      by_cases h : 2 ≤ m.sum (fun _ e => e)
      · filter_upwards [hc m hm h] with M hM _ using hM
      · exact Filter.Eventually.of_forall fun M h' => absurd h' h
    obtain ⟨M, hM⟩ := hc'.exists
    have : (F M).totalDegree ≤ 1 := by
      rw [← hsp M]
      refine Finset.sup_le fun m hm => ?_
      by_contra hgt
      rw [mem_support_iff, sp, coeff_map] at hm
      by_cases hs : m ∈ (lft d F).support
      · exact hm (hM m hs (by omega))
      · rw [notMem_support_iff.1 hs, map_zero] at hm
        exact hm rfl
    have := h2 M
    omega
  refine ⟨⟨?_, ?_⟩, hdeg⟩
  · intro hu
    have := ((isUnit_iff_totalDegree_of_isReduced).1 hu).2
    omega
  · intro G H hGH
    obtain ⟨G', rfl⟩ := MvPolynomial.map_surjective cc cc_surj G
    obtain ⟨H', rfl⟩ := MvPolynomial.map_surjective cc cc_surj H
    have hev : ∀ᶠ M in (UF : Filter ℕ), sp M (lft d F - G' * H') = 0 :=
      map_zero_iff _ (by rw [map_sub, map_mul, ← hGH, sub_self])
    have key : ∀ G' : MvPolynomial (Fin 2) (ℕ → ℝ), MvPolynomial.map cc G' ≠ 0 → (∀ᶠ M in (UF : Filter ℕ), IsUnit (sp M G')) → IsUnit (MvPolynomial.map cc G') := by
      intro G' h0 hu
      have hcoef : ∀ m ≠ 0, coeff m (MvPolynomial.map cc G') = 0 := by
        intro m hm
        rw [coeff_map, cc_zero]
        filter_upwards [hu] with M hM
        obtain ⟨r, _, hr⟩ := (isUnit_iff_eq_C_of_isReduced).1 hM
        have := congrArg (coeff m) hr
        rw [sp, coeff_map, coeff_C, if_neg (Ne.symm hm)] at this
        exact this
      have : MvPolynomial.map cc G' = C (coeff 0 (MvPolynomial.map cc G')) := by
        ext m
        rw [coeff_C]
        split_ifs with h
        · rw [h]
        · exact hcoef m (Ne.symm h)
      rw [this]
      refine IsUnit.map C (isUnit_iff_ne_zero.2 fun h => h0 ?_)
      rw [this, h, map_zero]
    have hFs0 : Fs ≠ 0 := by
      intro h; rw [h] at hdeg; simp at hdeg
    have hor : ∀ᶠ M in (UF : Filter ℕ), IsUnit (sp M G') ∨ IsUnit (sp M H') := by
      filter_upwards [hev] with M hM
      rw [map_sub, map_mul, hsp, sub_eq_zero] at hM
      exact (hF M).isUnit_or_isUnit hM
    rcases Ultrafilter.eventually_or.1 hor with h | h
    · exact Or.inl (key G' (fun h0 => hFs0 (by rw [hGH, h0, zero_mul])) h)
    · exact Or.inr (key H' (fun h0 => hFs0 (by rw [hGH, h0, mul_zero])) h)

lemma large (i : ℕ) : ∀ᶠ M in (UF : Filter ℕ), i ≤ M :=
  Filter.hyperfilter_le_cofinite (by rw [Nat.cofinite_eq_atTop]; exact Filter.eventually_ge_atTop i)

/-- uniform uniqueness, sequence form -/
theorem uniq_seq (d : ℕ) (F : ℕ → MvPolynomial (Fin 2) ℝ) (hF : ∀ M, Irreducible (F M)) (h2 : ∀ M, 2 ≤ (F M).totalDegree)
    (hd : ∀ M, (F M).totalDegree ≤ d) (y y' w : ℕ → Fin 2 → ℝ) (w' : ℕ → ℕ → Fin 2 → ℝ) (z p q z' : ℕ → ℕ → ℕ → Fin 2 → ℝ)
    (hw : ∀ M, ∀ i ≤ M, ∀ j ≤ M, w' M i = w' M j → i = j)
    (hcl : ∀ M, ∀ i ≤ M, ∀ j ≤ M, Cl (F M) (y M) (y' M) (w M) (w' M i) (z M i j) (p M i j) (q M i j) (z' M i j))
    (hinj : ∀ M, ∀ i ≤ M, ∀ j ≤ M, ∀ l ≤ M, p M i j = p M i l → q M i j = q M i l → j = l) : False := by
  obtain ⟨hirr, hdeg⟩ := irr_germ d F hF h2 hd
  have hsp : ∀ M, sp M (lft d F) = F M := fun M => sp_lft d F M (hd M)
  have hev : ∀ x : ℕ → Fin 2 → ℝ, (∀ᶠ M in (UF : Filter ℕ), eval (x M) (F M) = 0) → eval (gp x) (MvPolynomial.map cc (lft d F)) = 0 := by
    intro x hx
    rw [eval_gp, cc_zero]
    filter_upwards [hx] with M hM
    rw [hsp]; exact hM
  have hdt : ∀ a b c : ℕ → Fin 2 → ℝ, (∀ᶠ M in (UF : Filter ℕ), det (a M) (b M) (c M) = 0) → det (gp a) (gp b) (gp c) = 0 := by
    intro a b c h
    rw [det_gp, cc_zero]; exact h
  have C0 : ∀ i j, ∀ᶠ M in (UF : Filter ℕ), Cl (F M) (y M) (y' M) (w M) (w' M i) (z M i j) (p M i j) (q M i j) (z' M i j) := by
    intro i j
    filter_upwards [large i, large j] with M hi hj using hcl M i hi j hj
  refine uniq_field (MvPolynomial.map cc (lft d F)) hirr hdeg (gp y) (gp y') (gp w) (fun i => gp fun M => w' M i) ?_
    (fun i j => gp fun M => z M i j) (fun i j => gp fun M => p M i j) (fun i j => gp fun M => q M i j) (fun i j => gp fun M => z' M i j) ?_ ?_
  · intro i j hij
    obtain ⟨M, h1, h3, h4⟩ := (((gp_eq _ _).1 hij).and ((large i).and (large j))).exists
    exact hw M i h3 j h4 h1
  · intro i j
    exact ⟨hev _ ((C0 i j).mono fun M h => h.Fz), hev _ ((C0 i j).mono fun M h => h.Fp), hev _ ((C0 i j).mono fun M h => h.Fq),
      hev _ ((C0 i j).mono fun M h => h.Fz'), hdt _ _ _ ((C0 i j).mono fun M h => h.d1), hdt _ _ _ ((C0 i j).mono fun M h => h.d2),
      hdt _ _ _ ((C0 i j).mono fun M h => h.d3), hdt _ _ _ ((C0 i j).mono fun M h => h.d4), gp_ne _ _ ((C0 i j).mono fun M h => h.zy),
      gp_ne _ _ ((C0 i j).mono fun M h => h.zy'), gp_ne _ _ ((C0 i j).mono fun M h => h.py), gp_ne _ _ ((C0 i j).mono fun M h => h.pw),
      gp_ne _ _ ((C0 i j).mono fun M h => h.z'w), gp_ne _ _ ((C0 i j).mono fun M h => h.z'q)⟩
  · intro i j l hjl
    obtain ⟨e1, e2⟩ := Prod.mk.inj hjl
    obtain ⟨M, h1, h3, h4, h5, h6⟩ := (((gp_eq _ _).1 e1).and (((gp_eq _ _).1 e2).and ((large i).and ((large j).and (large l))))).exists
    exact hinj M i h4 j h5 l h6 h1 h3

open EuclideanGeometry

omit [Infinite k] in
lemma enum {α : Type*} (W : Finset α) (M : ℕ) (h : M < W.card) : ∃ g : ℕ → α, (∀ i ≤ M, g i ∈ W) ∧ ∀ i ≤ M, ∀ j ≤ M, g i = g j → i = j := by
  have hne : W.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x0, hx0⟩ := hne
  refine ⟨fun i => if hi : i < W.card then (W.equivFin.symm ⟨i, hi⟩ : α) else x0, fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · simp only [dif_pos (lt_of_le_of_lt hi h)]
    exact (W.equivFin.symm _).2
  · simp only [dif_pos (lt_of_le_of_lt hi h), dif_pos (lt_of_le_of_lt hj h)] at hij
    have := W.equivFin.symm.injective (Subtype.ext hij)
    simpa using this

lemma lineDet (u v z : ℝ²) (huv : u ≠ v) (hz : z ∈ line[ℝ, u, v]) : (v 1 - u 1) * (z 0 - u 0) = (v 0 - u 0) * (z 1 - u 1) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hz
  obtain ⟨r, rfl⟩ := hz
  simp [AffineMap.lineMap_apply]; ring

/-- coordinates -/
def co (p : ℝ²) : Fin 2 → ℝ := fun i => p i

lemma co_inj {p q : ℝ²} (h : co p = co q) : p = q := by
  ext i; exact congrFun h i

theorem uniq_main (d : ℕ) : ∃ M : ℕ, ∀ S : Finset ℝ²,
    ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree → F.totalDegree ≤ d →
      (∀ p ∈ S, eval (fun i => p i) F = 0) → ∀ v : ℝ² × ℝ², ∀ w : ℝ²,
      ∀ W : Finset ℝ², (∀ w' ∈ W, ∃ U : Finset (ℝ² × ℝ²), M < U.card ∧ ∀ u ∈ U, u.1 ∈ S ∧ u.2 ∈ S ∧
        (∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
          z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]) ∧
        (∃ z ∈ S, u.1 ≠ w ∧ u.2 ≠ w' ∧ z ≠ u.1 ∧ z ≠ w ∧ z ≠ u.2 ∧ z ≠ w' ∧
          z ∈ line[ℝ, u.1, w] ∧ z ∈ line[ℝ, u.2, w'])) → W.card ≤ M := by
  by_contra hcon
  push Not at hcon
  choose S F hF h2 hd hS v w W hW hWc using hcon
  have hdata : ∀ M, ∃ (w' : ℕ → Fin 2 → ℝ) (z p q z' : ℕ → ℕ → Fin 2 → ℝ),
      (∀ i ≤ M, ∀ j ≤ M, w' i = w' j → i = j) ∧
      (∀ i ≤ M, ∀ j ≤ M, Cl (F M) (co (v M).1) (co (v M).2) (co (w M)) (w' i) (z i j) (p i j) (q i j) (z' i j)) ∧
      ∀ i ≤ M, ∀ j ≤ M, ∀ l ≤ M, p i j = p i l → q i j = q i l → j = l := by
    intro M
    obtain ⟨g, hg, hginj⟩ := enum (W M) M (hWc M)
    have hi : ∀ i, ∃ z p q z' : ℕ → Fin 2 → ℝ, i ≤ M →
        (∀ j ≤ M, Cl (F M) (co (v M).1) (co (v M).2) (co (w M)) (co (g i)) (z j) (p j) (q j) (z' j)) ∧
        ∀ j ≤ M, ∀ l ≤ M, p j = p l → q j = q l → j = l := by
      intro i
      by_cases hiM : i ≤ M
      swap
      · exact ⟨0, 0, 0, 0, fun h => absurd h hiM⟩
      obtain ⟨U, hUc, hU⟩ := hW M (g i) (hg i hiM)
      obtain ⟨u, hu, huinj⟩ := enum U M hUc
      have hz : ∀ j, ∃ z z' : ℝ², j ≤ M → Cl (F M) (co (v M).1) (co (v M).2) (co (w M)) (co (g i)) (co z) (co (u j).1) (co (u j).2) (co z') := by
        intro j
        by_cases hj : j ≤ M
        swap
        · exact ⟨0, 0, fun h => absurd h hj⟩
        obtain ⟨hp, hq, ⟨z, hz, a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨z', hz', b1, b2, b3, b4, b5, b6, b7, b8⟩⟩ := hU _ (hu j hj)
        refine ⟨z, z', fun _ => ⟨hS M z hz, hS M _ hp, hS M _ hq, hS M z' hz', ?_, ?_, ?_, ?_, fun h => a4 (co_inj h), fun h => a6 (co_inj h),
          fun h => a1 (co_inj h), fun h => b1 (co_inj h), fun h => b4 (co_inj h), fun h => b5 (co_inj h)⟩⟩
        · have := lineDet _ _ _ a1 a7
          simp only [det, co]; first | linear_combination this | linear_combination (-1) * this
        · have := lineDet _ _ _ a2 a8
          simp only [det, co]; first | linear_combination this | linear_combination (-1) * this
        · have := lineDet _ _ _ b1 b7
          simp only [det, co]; first | linear_combination this | linear_combination (-1) * this
        · have := lineDet _ _ _ b2 b8
          simp only [det, co]; first | linear_combination this | linear_combination (-1) * this
      choose z z' hzz using hz
      refine ⟨fun j => co (z j), fun j => co (u j).1, fun j => co (u j).2, fun j => co (z' j), fun _ => ⟨fun j hj => hzz j hj, fun j hj l hl e1 e2 => ?_⟩⟩
      exact huinj j hj l hl (Prod.ext (co_inj e1) (co_inj e2))
    choose z p q z' hh using hi
    exact ⟨fun i => co (g i), z, p, q, z', fun i hi j hj h => hginj i hi j hj (co_inj h), fun i hi j hj => (hh i hi).1 j hj,
      fun i hi => (hh i hi).2⟩
  choose w' z p q z' c1 c2 c3 using hdata
  exact uniq_seq d F hF h2 hd _ _ _ w' z p q z' c1 c2 c3

lemma deg_germ (d : ℕ) (F : ℕ → MvPolynomial (Fin 2) ℝ) (h4 : ∀ M, 4 ≤ (F M).totalDegree) (hd : ∀ M, (F M).totalDegree ≤ d) :
    4 ≤ (MvPolynomial.map cc (lft d F)).totalDegree := by
  by_contra hlt
  push Not at hlt
  have hc' : ∀ᶠ M in (UF : Filter ℕ), ∀ m ∈ (lft d F).support, 4 ≤ m.sum (fun _ e => e) → coeff m (lft d F) M = 0 := by
    rw [Filter.eventually_all_finset]
    intro m _
    by_cases h : 4 ≤ m.sum (fun _ e => e)
    · have : coeff m (MvPolynomial.map cc (lft d F)) = 0 := by
        rw [← notMem_support_iff]
        intro hs
        have := le_totalDegree hs
        omega
      rw [coeff_map] at this
      filter_upwards [(cc_zero _).1 this] with M hM _ using hM
    · exact Filter.Eventually.of_forall fun M h' => absurd h' h
  obtain ⟨M, hM⟩ := hc'.exists
  have : (F M).totalDegree ≤ 3 := by
    rw [← sp_lft d F M (hd M)]
    refine Finset.sup_le fun m hm => ?_
    by_contra hgt
    rw [mem_support_iff, sp, coeff_map] at hm
    by_cases hs : m ∈ (lft d F).support
    · exact hm (hM m hs (by omega))
    · rw [notMem_support_iff.1 hs, map_zero] at hm
      exact hm rfl
  have := h4 M
  omega

/-- the field-level rarity statement over the ultrapower `K` -/
def FieldRare : Prop := ∀ F : MvPolynomial (Fin 2) K, Irreducible F → 4 ≤ F.totalDegree → ∀ y w : Fin 2 → K, y ≠ w →
  ∀ y' w' : ℕ → Fin 2 → K, Function.Injective y' → ∀ z p q z' : ℕ → ℕ → Fin 2 → K,
    (∀ i j, Cl F y (y' i) w (w' i) (z i j) (p i j) (q i j) (z' i j)) →
    (∀ i, Function.Injective fun j => (p i j, q i j)) → False

theorem rare_seq (B : FieldRare) (d : ℕ) (F : ℕ → MvPolynomial (Fin 2) ℝ) (hF : ∀ M, Irreducible (F M)) (h2 : ∀ M, 4 ≤ (F M).totalDegree)
    (hd : ∀ M, (F M).totalDegree ≤ d) (y w : ℕ → Fin 2 → ℝ) (hyw : ∀ M, y M ≠ w M) (y' w' : ℕ → ℕ → Fin 2 → ℝ) (z p q z' : ℕ → ℕ → ℕ → Fin 2 → ℝ)
    (hw : ∀ M, ∀ i ≤ M, ∀ j ≤ M, y' M i = y' M j → i = j)
    (hcl : ∀ M, ∀ i ≤ M, ∀ j ≤ M, Cl (F M) (y M) (y' M i) (w M) (w' M i) (z M i j) (p M i j) (q M i j) (z' M i j))
    (hinj : ∀ M, ∀ i ≤ M, ∀ j ≤ M, ∀ l ≤ M, p M i j = p M i l → q M i j = q M i l → j = l) : False := by
  obtain ⟨hirr, -⟩ := irr_germ d F hF (fun M => le_trans (by norm_num) (h2 M)) hd
  have hdeg := deg_germ d F h2 hd
  have hsp : ∀ M, sp M (lft d F) = F M := fun M => sp_lft d F M (hd M)
  have hev : ∀ x : ℕ → Fin 2 → ℝ, (∀ᶠ M in (UF : Filter ℕ), eval (x M) (F M) = 0) → eval (gp x) (MvPolynomial.map cc (lft d F)) = 0 := by
    intro x hx
    rw [eval_gp, cc_zero]
    filter_upwards [hx] with M hM
    rw [hsp]; exact hM
  have hdt : ∀ a b c : ℕ → Fin 2 → ℝ, (∀ᶠ M in (UF : Filter ℕ), det (a M) (b M) (c M) = 0) → det (gp a) (gp b) (gp c) = 0 := by
    intro a b c h
    rw [det_gp, cc_zero]; exact h
  have C0 : ∀ i j, ∀ᶠ M in (UF : Filter ℕ), Cl (F M) (y M) (y' M i) (w M) (w' M i) (z M i j) (p M i j) (q M i j) (z' M i j) := by
    intro i j
    filter_upwards [large i, large j] with M hi hj using hcl M i hi j hj
  refine B (MvPolynomial.map cc (lft d F)) hirr hdeg (gp y) (gp w) (gp_ne _ _ (Filter.Eventually.of_forall hyw)) (fun i => gp fun M => y' M i) (fun i => gp fun M => w' M i) ?_
    (fun i j => gp fun M => z M i j) (fun i j => gp fun M => p M i j) (fun i j => gp fun M => q M i j) (fun i j => gp fun M => z' M i j) ?_ ?_
  · intro i j hij
    obtain ⟨M, h1, h3, h4⟩ := (((gp_eq _ _).1 hij).and ((large i).and (large j))).exists
    exact hw M i h3 j h4 h1
  · intro i j
    exact ⟨hev _ ((C0 i j).mono fun M h => h.Fz), hev _ ((C0 i j).mono fun M h => h.Fp), hev _ ((C0 i j).mono fun M h => h.Fq),
      hev _ ((C0 i j).mono fun M h => h.Fz'), hdt _ _ _ ((C0 i j).mono fun M h => h.d1), hdt _ _ _ ((C0 i j).mono fun M h => h.d2),
      hdt _ _ _ ((C0 i j).mono fun M h => h.d3), hdt _ _ _ ((C0 i j).mono fun M h => h.d4), gp_ne _ _ ((C0 i j).mono fun M h => h.zy),
      gp_ne _ _ ((C0 i j).mono fun M h => h.zy'), gp_ne _ _ ((C0 i j).mono fun M h => h.py), gp_ne _ _ ((C0 i j).mono fun M h => h.pw),
      gp_ne _ _ ((C0 i j).mono fun M h => h.z'w), gp_ne _ _ ((C0 i j).mono fun M h => h.z'q)⟩
  · intro i j l hjl
    obtain ⟨e1, e2⟩ := Prod.mk.inj hjl
    obtain ⟨M, h1, h3, h4, h5, h6⟩ := (((gp_eq _ _).1 e1).and (((gp_eq _ _).1 e2).and ((large i).and ((large j).and (large l))))).exists
    exact hinj M i h4 j h5 l h6 h1 h3

open EuclideanGeometry
theorem rare_main (B : FieldRare) (d : ℕ) : ∃ M : ℕ, ∀ S : Finset ℝ²,
    ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
      (∀ p ∈ S, eval (fun i => p i) F = 0) → ∀ y w : ℝ², y ≠ w →
      ∀ W : Finset ℝ², (∀ y' ∈ W, ∃ w' : ℝ², ∃ U : Finset (ℝ² × ℝ²), M < U.card ∧ ∀ u ∈ U, u.1 ∈ S ∧ u.2 ∈ S ∧
        (∃ z ∈ S, u.1 ≠ y ∧ u.2 ≠ y' ∧ z ≠ u.1 ∧ z ≠ y ∧ z ≠ u.2 ∧ z ≠ y' ∧
          z ∈ line[ℝ, u.1, y] ∧ z ∈ line[ℝ, u.2, y']) ∧
        (∃ z ∈ S, u.1 ≠ w ∧ u.2 ≠ w' ∧ z ≠ u.1 ∧ z ≠ w ∧ z ≠ u.2 ∧ z ≠ w' ∧
          z ∈ line[ℝ, u.1, w] ∧ z ∈ line[ℝ, u.2, w'])) → W.card ≤ M := by
  by_contra hcon
  push Not at hcon
  choose S F hF h2 hd hS y w hyw W hW hWc using hcon
  have hdata : ∀ M, ∃ (y' w' : ℕ → Fin 2 → ℝ) (z p q z' : ℕ → ℕ → Fin 2 → ℝ),
      (∀ i ≤ M, ∀ j ≤ M, y' i = y' j → i = j) ∧
      (∀ i ≤ M, ∀ j ≤ M, Cl (F M) (co (y M)) (y' i) (co (w M)) (w' i) (z i j) (p i j) (q i j) (z' i j)) ∧
      ∀ i ≤ M, ∀ j ≤ M, ∀ l ≤ M, p i j = p i l → q i j = q i l → j = l := by
    intro M
    obtain ⟨g, hg, hginj⟩ := enum (W M) M (hWc M)
    have hi : ∀ i, ∃ (w' : Fin 2 → ℝ) (z p q z' : ℕ → Fin 2 → ℝ), i ≤ M →
        (∀ j ≤ M, Cl (F M) (co (y M)) (co (g i)) (co (w M)) w' (z j) (p j) (q j) (z' j)) ∧
        ∀ j ≤ M, ∀ l ≤ M, p j = p l → q j = q l → j = l := by
      intro i
      by_cases hiM : i ≤ M
      swap
      · exact ⟨0, 0, 0, 0, 0, fun h => absurd h hiM⟩
      obtain ⟨w', U, hUc, hU⟩ := hW M (g i) (hg i hiM)
      obtain ⟨u, hu, huinj⟩ := enum U M hUc
      have hz : ∀ j, ∃ z z' : ℝ², j ≤ M → Cl (F M) (co (y M)) (co (g i)) (co (w M)) (co w') (co z) (co (u j).1) (co (u j).2) (co z') := by
        intro j
        by_cases hj : j ≤ M
        swap
        · exact ⟨0, 0, fun h => absurd h hj⟩
        obtain ⟨hp, hq, ⟨z, hz, a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨z', hz', b1, b2, b3, b4, b5, b6, b7, b8⟩⟩ := hU _ (hu j hj)
        refine ⟨z, z', fun _ => ⟨hS M z hz, hS M _ hp, hS M _ hq, hS M z' hz', ?_, ?_, ?_, ?_, fun h => a4 (co_inj h), fun h => a6 (co_inj h),
          fun h => a1 (co_inj h), fun h => b1 (co_inj h), fun h => b4 (co_inj h), fun h => b5 (co_inj h)⟩⟩
        · have := lineDet _ _ _ a1 a7
          simp only [det, co]; first | linear_combination this | linear_combination (-1) * this
        · have := lineDet _ _ _ a2 a8
          simp only [det, co]; first | linear_combination this | linear_combination (-1) * this
        · have := lineDet _ _ _ b1 b7
          simp only [det, co]; first | linear_combination this | linear_combination (-1) * this
        · have := lineDet _ _ _ b2 b8
          simp only [det, co]; first | linear_combination this | linear_combination (-1) * this
      choose z z' hzz using hz
      refine ⟨co w', fun j => co (z j), fun j => co (u j).1, fun j => co (u j).2, fun j => co (z' j), fun _ => ⟨fun j hj => hzz j hj, fun j hj l hl e1 e2 => ?_⟩⟩
      exact huinj j hj l hl (Prod.ext (co_inj e1) (co_inj e2))
    choose w' z p q z' hh using hi
    exact ⟨fun i => co (g i), w', z, p, q, z', fun i hi j hj h => hginj i hi j hj (co_inj h), fun i hi j hj => (hh i hi).1 j hj,
      fun i hi => (hh i hi).2⟩
  choose y' w' z p q z' c1 c2 c3 using hdata
  exact rare_seq B d F hF h2 hd (fun M => co (y M)) (fun M => co (w M)) (fun M h => hyw M (co_inj h)) y' w' z p q z' c1 c2 c3

/-! ### Common function field for infinitely many partners -/

omit [Infinite k] in
/-- four-point relation by derivations: if `z` moves on a curve and `y'` is fixed, the third point `q`
of the line `z y'` moves with the speed forced by the tangent slopes. -/
lemma deriv_rel {L : Type*} [Field L] [Algebra k L] (δ : Derivation k L L) (a b u v t s : L) (c1 c2 : k)
    (hcol : (v - algebraMap k L c2) * (a - algebraMap k L c1) = (u - algebraMap k L c1) * (b - algebraMap k L c2))
    (hb : δ b = t * δ a) (hv : δ v = s * δ u) (ha : a ≠ algebraMap k L c1) :
    δ u * (s - (b - algebraMap k L c2) / (a - algebraMap k L c1)) * (a - algebraMap k L c1) =
      δ a * (t - (b - algebraMap k L c2) / (a - algebraMap k L c1)) * (u - algebraMap k L c1) := by
  have h := congrArg δ hcol
  simp only [Derivation.leibniz, map_sub, Derivation.map_algebraMap, sub_zero, smul_eq_mul, hb, hv] at h
  have ha' : a - algebraMap k L c1 ≠ 0 := sub_ne_zero.2 ha
  have hvv : v - algebraMap k L c2 = (u - algebraMap k L c1) * ((b - algebraMap k L c2) / (a - algebraMap k L c1)) := by
    field_simp; exact hcol
  set m := (b - algebraMap k L c2) / (a - algebraMap k L c1)
  have hbm : b - algebraMap k L c2 = m * (a - algebraMap k L c1) := by simp only [m]; field_simp
  rw [hvv, hbm] at h
  linear_combination h

omit [Infinite k] in
/-- envelope: a moving line with nonconstant slope touches at one point only -/
lemma envelope {L : Type*} [Field L] [Algebra k L] (δ : Derivation k L L) (a b u v m : L)
    (h1 : v - b = m * (u - a)) (hb : δ b = m * δ a) (hv : δ v = m * δ u) (hm : δ m ≠ 0) : u = a := by
  have h := congrArg δ h1
  simp only [Derivation.leibniz, map_sub, smul_eq_mul, hb, hv] at h
  have : (u - a) * δ m = 0 := by linear_combination -h
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hm)

omit [Infinite k] in
/-- if the tangent at `z` passes through `r`, and `r` moves on the curve with slope `s`, the
tangent line moves unless `r` follows the envelope -/
lemma through {L : Type*} [Field L] [Algebra k L] (δ : Derivation k L L) (a b u v m s : L)
    (h1 : v - b = m * (u - a)) (hb : δ b = m * δ a) (hv : δ v = s * δ u) : δ u * (s - m) = δ m * (u - a) := by
  have h := congrArg δ h1
  simp only [Derivation.leibniz, map_sub, smul_eq_mul, hb, hv] at h
  linear_combination h

omit [Infinite k] in
/-- generic point of a prime -/
lemma gen_point (P : Ideal (MvPolynomial Sg k)) [hP : P.IsPrime] :
    ∃ x : Fin 4 → Fin 2 → FractionRing (MvPolynomial Sg k ⧸ P),
      ∀ f : MvPolynomial Sg k, aeval (fun s : Sg => x s.1 s.2) f = 0 ↔ f ∈ P := by
  let L := FractionRing (MvPolynomial Sg k ⧸ P)
  let π : MvPolynomial Sg k →ₐ[k] L := (IsScalarTower.toAlgHom k (MvPolynomial Sg k ⧸ P) L).comp (Ideal.Quotient.mkₐ k P)
  refine ⟨fun m i => π (X (m, i)), fun f => ?_⟩
  have e : (aeval (fun s : Sg => π (X (s.1, s.2)))) = π := MvPolynomial.algHom_ext fun s => by simp
  rw [e]
  change algebraMap (MvPolynomial Sg k ⧸ P) L (Ideal.Quotient.mk P f) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ L), Ideal.Quotient.eq_zero_iff_mem]

/-- forget `q`: replace it by `p` -/
noncomputable def fg : MvPolynomial Sg k →ₐ[k] MvPolynomial Sg k :=
  aeval fun s => X ((![0, 1, 1, 3] : Fin 4 → Fin 4) s.1, s.2)

omit [Infinite k] in
lemma ev_fg (z p q z' : Fin 2 → k) (f : MvPolynomial Sg k) : eval (tup z p q z') (fg f) = eval (tup z p p z') f := by
  have : (eval (tup z p q z')).comp (fg : MvPolynomial Sg k →ₐ[k] MvPolynomial Sg k).toRingHom = eval (tup z p p z') := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun s => ?_)
    · simp [fg]
    · obtain ⟨m, i⟩ := s
      fin_cases m <;> simp [fg, tup]
  exact congrArg (fun φ : MvPolynomial Sg k →+* k => φ f) this

/-- one prime for infinitely many partners -/
theorem common_prime (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (y w : Fin 2 → k)
    (y' w' : ℕ → Fin 2 → k) (z p q z' : ℕ → ℕ → Fin 2 → k)
    (h : ∀ i j, Cl F y (y' i) w (w' i) (z i j) (p i j) (q i j) (z' i j))
    (inj : ∀ i, Function.Injective fun j => (p i j, q i j)) :
    ∃ (I : Set ℕ) (P0 : Ideal (MvPolynomial Sg k)), I.Infinite ∧ P0.IsPrime ∧ ∀ i ∈ I,
      ∃ (J : Set ℕ) (Pf : Ideal (MvPolynomial Sg k)), J.Infinite ∧ Pf.IsPrime ∧
        (∀ f, f ∈ Pf ↔ ∀ j ∈ J, eval (tup (z i j) (p i j) (q i j) (z' i j)) f = 0) ∧
        (∀ f, (J ∩ {j | eval (tup (z i j) (p i j) (q i j) (z' i j)) f = 0}).Infinite → f ∈ Pf) ∧
        Pf.comap (fg : MvPolynomial Sg k →ₐ[k] MvPolynomial Sg k).toRingHom = P0 := by
  choose J Pf hJ hPp hP hbig using fun i => prime_exists fun j => tup (z i j) (p i j) (q i j) (z' i j)
  let P : ℕ → Ideal (MvPolynomial Sg k) := fun i => (Pf i).comap (fg : MvPolynomial Sg k →ₐ[k] MvPolynomial Sg k).toRingHom
  have hPprime : ∀ i, (P i).IsPrime := fun i => by
    have := hPp i
    exact Ideal.comap_isPrime _ _
  have hPm : ∀ i f, f ∈ P i ↔ ∀ j ∈ J i, eval (tup (z i j) (p i j) (p i j) (z' i j)) f = 0 := by
    intro i f
    change fg f ∈ Pf i ↔ _
    rw [hP]
    exact forall₂_congr fun j _ => by rw [ev_fg]
  have fib := fun i => inf_fib F hF h2 y (y' i) w (w' i) (z i) (p i) (q i) (z' i) (J i) (hJ i) (fun j _ => h i j) (inj i)
  have inf_of : ∀ i (g : ℕ → Fin 2 → k), (∀ c, (J i ∩ {j | g j = c}).Finite) → (g '' (J i)).Infinite := by
    intro i g hg hfin
    refine hJ i ((hfin.biUnion (t := fun c => J i ∩ {j | g j = c}) fun c _ => hg c).subset fun j hj => ?_)
    exact Set.mem_biUnion (x := g j) ⟨j, hj, rfl⟩ ⟨hj, rfl⟩
  let T : ℕ → ℕ → Sg → k := fun i j => tup (z i j) (p i j) (p i j) (z' i j)
  have T0 : ∀ i j, (fun a => T i j (0, a)) = z i j := fun _ _ => rfl
  have T1 : ∀ i j, (fun a => T i j (1, a)) = p i j := fun _ _ => rfl
  have hFm : ∀ i m, at' m F ∈ P i := by
    intro i m
    rw [hPm]
    intro j _
    rw [ev_at]
    fin_cases m
    · exact (h i j).Fz
    · exact (h i j).Fp
    · exact (h i j).Fp
    · exact (h i j).Fz'
  have hz : ∀ i ρ, at' 0 ρ ∈ P i → F ∣ ρ := by
    intro i ρ hρ
    by_contra hnd
    refine inf_of i (z i) (fib i).1 ((weak_bezout F ρ hF h2 hnd).subset ?_)
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨(h i j).Fz, ?_⟩
    have := (hPm i _).1 hρ j hj
    rwa [ev_at] at this
  have e1 : ∀ i, dtP y 0 1 ∈ P i := fun i => (hPm i _).2 fun j _ => by rw [ev_dt]; exact (h i j).d1
  have e2 : ∀ i, dtP y 0 2 ∈ P i := fun i => (hPm i _).2 fun j _ => by rw [ev_dt]; exact (h i j).d1
  have e3 : ∀ i, dtP w 1 3 ∈ P i := fun i => (hPm i _).2 fun j _ => by rw [ev_dt]; exact (h i j).d3
  have nl : ∀ i (a : Fin 2 → k) (m : Fin 4) (g : ℕ → Fin 2 → k), (∀ j, (fun s => T i j (m, s)) = g j) → (∀ j, g j ≠ a) →
      ∃ c, lnF F a m c ∉ P i := by
    intro i a m g hg hne
    by_contra hc
    push Not at hc
    obtain ⟨j, hj⟩ := (hJ i).nonempty
    refine no_line F hF h2 a (g j) (hne j).symm fun c => ?_
    have := (hPm i _).1 (hc c) j hj
    rwa [ev_ln, hg] at this
  have nd : ∀ i (a : Fin 2 → k) (m : Fin 4) (g : ℕ → Fin 2 → k), (∀ j, (fun s => T i j (m, s)) = g j) → (∀ j, g j ≠ a) →
      ∃ s, (X (m, s) - C (a s) : MvPolynomial Sg k) ∉ P i := by
    intro i a m g hg hne
    by_contra hc
    push Not at hc
    obtain ⟨j, hj⟩ := (hJ i).nonempty
    refine hne j ?_
    ext s
    have := (hPm i _).1 (hc s) j hj
    simp only [map_sub, eval_X, eval_C] at this
    rw [← hg j]
    exact sub_eq_zero.1 this
  let Id : Ideal (MvPolynomial Sg k) := ⨅ i, P i
  have hmin : ∀ i, P i ∈ Id.minimalPrimes := by
    intro i
    have := hPprime i
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le (I := Id) (J := P i) (iInf_le _ i)
    have hIQ : Id ≤ Q := hQ.1.2
    have mem : ∀ f, (∀ i, f ∈ P i) → f ∈ Q := fun f hf => hIQ (by simp only [Id, Submodule.mem_iInf]; exact hf)
    obtain ⟨c1, hc1⟩ := nl i y 0 (z i) (T0 i) (fun j => (h i j).zy)
    obtain ⟨c3, hc3⟩ := nl i w 1 (p i) (T1 i) (fun j => (h i j).pw)
    obtain ⟨s1, hs1⟩ := nd i y 0 (z i) (T0 i) (fun j => (h i j).zy)
    obtain ⟨s3, hs3⟩ := nd i w 1 (p i) (T1 i) (fun j => (h i j).pw)
    have hle := incomp F y y w Q (P i) hQ.1.1 hQP (fun m => mem _ fun i => hFm i m) (mem _ e1) (mem _ e2) (mem _ e3)
      ⟨c1, fun hh => hc1 (hQP hh)⟩ ⟨c1, fun hh => hc1 (hQP hh)⟩ ⟨c3, fun hh => hc3 (hQP hh)⟩
      ⟨s1, fun hh => hs1 (hQP hh)⟩ ⟨s1, fun hh => hs1 (hQP hh)⟩ ⟨s3, fun hh => hs3 (hQP hh)⟩ (hz i)
    rw [le_antisymm hle hQP]
    exact hQ
  have hfin : Id.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ Id
  obtain ⟨P0, hP0, hinf⟩ : ∃ P0 ∈ Id.minimalPrimes, {i | P i = P0}.Infinite := by
    by_contra hc
    push Not at hc
    refine Set.infinite_univ ((hfin.biUnion (t := fun Q => {i | P i = Q}) fun Q hQ => hc Q hQ).subset ?_)
    intro i _
    exact Set.mem_biUnion (hmin i) rfl
  exact ⟨{i | P i = P0}, P0, hinf, hP0.1.1, fun i hi => ⟨J i, Pf i, hJ i, hPp i, hP i, hbig i, hi⟩⟩

/-- constants as points over an extension -/
def cst (L : Type*) [Field L] [Algebra k L] (a : Fin 2 → k) : Fin 2 → L := fun i => algebraMap k L (a i)

omit [Infinite k] in
/-- the intersection of two lines defined over `E` is defined over `E` -/
lemma cramer {E L : Type*} [Field E] [Field L] [Algebra k E] [Algebra k L] (ι : E →ₐ[k] L) (F : MvPolynomial (Fin 2) k)
    (y' w' : Fin 2 → k) (ζ z' : Fin 2 → E) (q : Fin 2 → L) (hFq : aeval q F = 0)
    (l1 : det (cst L y') (fun i => ι (ζ i)) q = 0)
    (l2 : det (fun i => ι (z' i)) q (cst L w') = 0)
    (hD : (ζ 0 - algebraMap k E (y' 0)) * (algebraMap k E (w' 1) - z' 1) - (ζ 1 - algebraMap k E (y' 1)) * (algebraMap k E (w' 0) - z' 0) ≠ 0) :
    ∃ Q : Fin 2 → E, (fun i => ι (Q i)) = q ∧ aeval Q F = 0 ∧ det (cst E y') ζ Q = 0 ∧ det z' Q (cst E w') = 0 := by
  have hinj : Function.Injective ι := ι.toRingHom.injective
  have hc : ∀ c : k, ι (algebraMap k E c) = algebraMap k L c := fun c => ι.commutes c
  obtain ⟨Dt, hDt⟩ : ∃ Dt, Dt = (ζ 0 - algebraMap k E (y' 0)) * (algebraMap k E (w' 1) - z' 1) - (ζ 1 - algebraMap k E (y' 1)) * (algebraMap k E (w' 0) - z' 0) := ⟨_, rfl⟩
  obtain ⟨Nt, hNt⟩ : ∃ Nt, Nt = -((algebraMap k E (y' 0) - z' 0) * (algebraMap k E (w' 1) - z' 1) - (algebraMap k E (y' 1) - z' 1) * (algebraMap k E (w' 0) - z' 0)) := ⟨_, rfl⟩
  rw [← hDt] at hD
  have hs : Nt / Dt * Dt = Nt := div_mul_cancel₀ _ hD
  have hQ : (fun i => ι (pt (cst E y') ζ (Nt / Dt) i)) = q := by
    have hne : cst L y' ≠ fun i => ι (ζ i) := by
      intro h
      apply hD
      have h0 : algebraMap k L (y' 0) = ι (ζ 0) := congrFun h 0
      have h1 : algebraMap k L (y' 1) = ι (ζ 1) := congrFun h 1
      rw [← hc] at h0 h1
      rw [hDt, ← hinj h0, ← hinj h1]
      simp
    obtain ⟨τ, rfl⟩ := det_pt _ _ _ hne l1
    have hτD : τ * ι Dt = ι Nt := by
      simp only [det, pt, cst] at l2
      rw [hDt, hNt]
      simp only [map_sub, map_mul, map_neg, hc]
      linear_combination l2
    have hDL : ι Dt ≠ 0 := fun h => hD (hinj (by rw [h, map_zero]))
    have hτs : τ = ι (Nt / Dt) := by rw [map_div₀]; exact (eq_div_iff hDL).2 hτD
    rw [hτs]
    ext i
    simp only [pt, cst, map_add, map_mul, map_sub, hc]
  refine ⟨pt (cst E y') ζ (Nt / Dt), hQ, ?_, ?_, ?_⟩
  · apply hinj
    rw [map_zero]
    have e : ι.comp (aeval (pt (cst E y') ζ (Nt / Dt))) = aeval (fun i => ι (pt (cst E y') ζ (Nt / Dt) i)) :=
      MvPolynomial.algHom_ext fun i => by simp
    have : ι (aeval (pt (cst E y') ζ (Nt / Dt)) F) = aeval (fun i => ι (pt (cst E y') ζ (Nt / Dt) i)) F := by rw [← e]; rfl
    rw [this, hQ]; exact hFq
  · simp only [det, pt]; ring
  · rw [hDt, hNt] at hs
    simp only [det, pt, cst]
    rw [hDt, hNt]
    linear_combination hs

omit [Infinite k] in
/-- embedding of the common field -/
lemma embed (P0 Pf : Ideal (MvPolynomial Sg k)) [P0.IsPrime] [Pf.IsPrime]
    (hcomap : Pf.comap (fg : MvPolynomial Sg k →ₐ[k] MvPolynomial Sg k).toRingHom = P0) :
    ∃ ι : FractionRing (MvPolynomial Sg k ⧸ P0) →ₐ[k] FractionRing (MvPolynomial Sg k ⧸ Pf),
      ∀ f, ι (algebraMap _ _ (Ideal.Quotient.mk P0 f)) = algebraMap _ _ (Ideal.Quotient.mk Pf (fg f)) := by
  let θ : MvPolynomial Sg k →ₐ[k] (MvPolynomial Sg k ⧸ Pf) := (Ideal.Quotient.mkₐ k Pf).comp fg
  have hθ : ∀ f, θ f = 0 ↔ f ∈ P0 := by
    intro f
    change Ideal.Quotient.mk Pf (fg f) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hcomap]; rfl
  let ψ0 : (MvPolynomial Sg k ⧸ P0) →ₐ[k] (MvPolynomial Sg k ⧸ Pf) := Ideal.Quotient.liftₐ P0 θ fun a ha => (hθ a).2 ha
  have hψ0 : Function.Injective ψ0 := by
    rw [injective_iff_map_eq_zero]
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    intro hf
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (hθ f).1 hf
  let ψ : (MvPolynomial Sg k ⧸ P0) →ₐ[k] FractionRing (MvPolynomial Sg k ⧸ Pf) := (IsScalarTower.toAlgHom k _ _).comp ψ0
  have hψ : Function.Injective ψ := fun a b h => hψ0 (IsFractionRing.injective (MvPolynomial Sg k ⧸ Pf) (FractionRing (MvPolynomial Sg k ⧸ Pf)) h)
  refine ⟨IsFractionRing.liftAlgHom (g := ψ) hψ, fun f => ?_⟩
  rw [IsFractionRing.coe_liftAlgHom]
  exact IsFractionRing.lift_algebraMap hψ _

/-! ### The residual identity -/
omit [Infinite k] in
/-- chain rule for a derivation over the constants -/
lemma chain {L : Type*} [Field L] [Algebra k L] (δ : Derivation k L L) (x : Fin 2 → L) (F : MvPolynomial (Fin 2) k) :
    δ (aeval x F) = aeval x (pderiv 0 F) * δ (x 0) + aeval x (pderiv 1 F) * δ (x 1) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, pderiv_X]
    fin_cases i
    · simp; ring
    · simp; ring

/-- restriction of `F` to the line `v = m u + c` -/
noncomputable def lineP {L : Type*} [Field L] [Algebra k L] (F : MvPolynomial (Fin 2) k) (m c : L) : Polynomial L :=
  aeval ![Polynomial.X, Polynomial.C m * Polynomial.X + Polynomial.C c] F

omit [Infinite k] in
lemma lineP_eval {L : Type*} [Field L] [Algebra k L] (F : MvPolynomial (Fin 2) k) (m c t : L) :
    (lineP F m c).eval t = aeval ![t, m * t + c] F := by
  unfold lineP
  induction F using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Polynomial.eval_mul, hp]
    congr 1
    fin_cases i <;> simp

omit [Infinite k] in
lemma lineP_deriv {L : Type*} [Field L] [Algebra k L] (F : MvPolynomial (Fin 2) k) (m c t : L) :
    (Polynomial.derivative (lineP F m c)).eval t = aeval ![t, m * t + c] (pderiv 0 F) + m * aeval ![t, m * t + c] (pderiv 1 F) := by
  unfold lineP
  induction F using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]; ring
  | mul_X p i hp =>
    have ev := lineP_eval p m c t
    unfold lineP at ev
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, hp, ev, Derivation.leibniz,
      smul_eq_mul, map_add, pderiv_X]
    fin_cases i
    · simp; ring
    · simp; ring

omit [Infinite k] in
/-- **Residual identity.** A line `v = m u + c` through the constant point with abscissa `c1` meets the curve at `z`
(abscissa `a`), `q` (abscissa `u`), and the zeros of `G`. If it moves with `z`, then
`δu * G(u) * F_v(z) = - δa * G(a) * F_v(q)`. -/
theorem residual {L : Type*} [Field L] [Algebra k L] (δ : Derivation k L L) (F : MvPolynomial (Fin 2) k) (m c a u : L) (c1 c2 : k)
    (G : Polynomial L) (hy : algebraMap k L c2 = m * algebraMap k L c1 + c)
    (hG : lineP F m c = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (algebraMap k L c1)) * (Polynomial.X - Polynomial.C u) * G)
    (hac : a ≠ algebraMap k L c1) (huc : u ≠ algebraMap k L c1) (hau : a ≠ u)
    (hFa : aeval ![a, m * a + c] (pderiv 1 F) ≠ 0) (hFu : aeval ![u, m * u + c] (pderiv 1 F) ≠ 0) :
    δ u * G.eval u * aeval ![a, m * a + c] (pderiv 1 F) = - (δ a * G.eval a * aeval ![u, m * u + c] (pderiv 1 F)) := by
  set A := algebraMap k L c1
  have ea : aeval ![a, m * a + c] F = 0 := by rw [← lineP_eval, hG]; simp
  have eu : aeval ![u, m * u + c] F = 0 := by rw [← lineP_eval, hG]; simp
  have ca := chain δ ![a, m * a + c] F
  have cu := chain δ ![u, m * u + c] F
  rw [ea, map_zero] at ca
  rw [eu, map_zero] at cu
  have da : (Polynomial.derivative (lineP F m c)).eval a = (a - A) * (a - u) * G.eval a := by
    rw [hG]; simp [Polynomial.derivative_mul]
  have du : (Polynomial.derivative (lineP F m c)).eval u = (u - a) * (u - A) * G.eval u := by
    rw [hG]; simp [Polynomial.derivative_mul]
  rw [lineP_deriv] at da du
  have hc := congrArg δ hy
  simp only [map_add, Derivation.leibniz, smul_eq_mul, Derivation.map_algebraMap, mul_zero, zero_add, A] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, Derivation.leibniz, smul_eq_mul] at ca cu
  set Fa0 := aeval ![a, m * a + c] (pderiv 0 F)
  set Fa1 := aeval ![a, m * a + c] (pderiv 1 F)
  set Fu0 := aeval ![u, m * u + c] (pderiv 0 F)
  set Fu1 := aeval ![u, m * u + c] (pderiv 1 F)
  have dc : δ c = - (A * δ m) := by linear_combination -hc
  -- the two motions
  have Ma : δ a * ((a - A) * (a - u) * G.eval a) = - (Fa1 * ((a - A) * δ m)) := by
    rw [← da]; rw [dc] at ca; linear_combination -ca
  have Mu : δ u * ((u - a) * (u - A) * G.eval u) = - (Fu1 * ((u - A) * δ m)) := by
    rw [← du]; rw [dc] at cu; linear_combination -cu
  have h1 : a - A ≠ 0 := sub_ne_zero.2 hac
  have h2 : u - A ≠ 0 := sub_ne_zero.2 huc
  have h3 : a - u ≠ 0 := sub_ne_zero.2 hau
  have Ma' : δ a * (a - u) * G.eval a = - (Fa1 * δ m) := mul_left_cancel₀ h1 (by linear_combination Ma)
  have Mu' : δ u * (u - a) * G.eval u = - (Fu1 * δ m) := mul_left_cancel₀ h2 (by linear_combination Mu)
  refine mul_left_cancel₀ h3 ?_
  linear_combination (-Fa1) * Mu' + Fu1 * Ma'

omit [Infinite k] in
/-- two lines through the same moving point `q` -/
theorem residual_two {L : Type*} [Field L] [Algebra k L] (δ : Derivation k L L) (F : MvPolynomial (Fin 2) k)
    (m c a m' c' a' u : L) (c1 c2 d1 d2 : k) (G G' : Polynomial L)
    (hy : algebraMap k L c2 = m * algebraMap k L c1 + c) (hw : algebraMap k L d2 = m' * algebraMap k L d1 + c')
    (hG : lineP F m c = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (algebraMap k L c1)) * (Polynomial.X - Polynomial.C u) * G)
    (hG' : lineP F m' c' = (Polynomial.X - Polynomial.C a') * (Polynomial.X - Polynomial.C (algebraMap k L d1)) * (Polynomial.X - Polynomial.C u) * G')
    (hq : m * u + c = m' * u + c')
    (n1 : a ≠ algebraMap k L c1) (n2 : u ≠ algebraMap k L c1) (n3 : a ≠ u)
    (n1' : a' ≠ algebraMap k L d1) (n2' : u ≠ algebraMap k L d1) (n3' : a' ≠ u)
    (hFa : aeval ![a, m * a + c] (pderiv 1 F) ≠ 0) (hFa' : aeval ![a', m' * a' + c'] (pderiv 1 F) ≠ 0)
    (hFu : aeval ![u, m * u + c] (pderiv 1 F) ≠ 0) :
    δ a * G.eval a * G'.eval u * aeval ![a', m' * a' + c'] (pderiv 1 F) =
      δ a' * G'.eval a' * G.eval u * aeval ![a, m * a + c] (pderiv 1 F) := by
  have r1 := residual δ F m c a u c1 c2 G hy hG n1 n2 n3 hFa hFu
  have hFu' : aeval ![u, m' * u + c'] (pderiv 1 F) ≠ 0 := by rw [← hq]; exact hFu
  have r2 := residual δ F m' c' a' u d1 d2 G' hw hG' n1' n2' n3' hFa' hFu'
  rw [← hq] at r2
  refine mul_left_cancel₀ hFu ?_
  linear_combination (G'.eval u * aeval ![a', m' * a' + c'] (pderiv 1 F)) * r1 - (G.eval u * aeval ![a, m * a + c] (pderiv 1 F)) * r2

omit [Infinite k] in
/-- three points of one line -/
lemma det_three {L : Type*} [Field L] (a b z w : Fin 2 → L) (hzw : z ≠ w) (h1 : det a z w = 0) (h2 : det b z w = 0) : det a b z = 0 := by
  refine coll z w a b hzw ?_ ?_
  · simp only [det] at h1 ⊢; linear_combination h1
  · simp only [det] at h2 ⊢; linear_combination h2

/-- The line `z y'` meets `z'` for at most one constant `y'`, when `z` is generic and `z ≠ z'`. -/
lemma lines_differ {L : Type*} [Field L] [Algebra k L] (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree)
    (ζ z' : Fin 2 → L) (hgen : ∀ ρ : MvPolynomial (Fin 2) k, aeval ζ ρ = 0 → F ∣ ρ) (hne : ζ ≠ z')
    (a b : Fin 2 → k) (hab : a ≠ b) (ha : det (cst L a) ζ z' = 0) (hb : det (cst L b) ζ z' = 0) : False := by
  have h := det_three (cst L a) (cst L b) ζ z' hne ha hb
  let ρ : MvPolynomial (Fin 2) k := C (b 0 - a 0) * (X 1 - C (a 1)) - C (b 1 - a 1) * (X 0 - C (a 0))
  have hρ : aeval ζ ρ = 0 := by
    simp only [det, cst] at h
    simp only [ρ, map_sub, map_mul, aeval_C, aeval_X]
    linear_combination h
  have hρ0 : ρ ≠ 0 := by
    intro h0
    have e : ∀ v : Fin 2 → k, (b 0 - a 0) * (v 1 - a 1) - (b 1 - a 1) * (v 0 - a 0) = 0 := by
      intro v
      have := congrArg (eval v) h0
      simpa [ρ] using this
    have e1 := e ![a 0, a 1 + 1]
    have e2 := e ![a 0 + 1, a 1]
    simp at e1 e2
    refine hab ?_
    ext i; fin_cases i
    · exact (sub_eq_zero.1 e1).symm
    · exact (sub_eq_zero.1 e2)
  obtain ⟨g, hg⟩ := hgen ρ hρ
  have hg0 : g ≠ 0 := fun h' => hρ0 (by rw [hg, h', mul_zero])
  have hd : ρ.totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
  rw [hg, totalDegree_mul_of_isDomain hF.ne_zero hg0] at hd
  omega

/-- If `z` is generic, `p ≠ z` is on the line `y z`, and `z` is on the line `w p`, then `y = w`. -/
lemma z_ne_z' {L : Type*} [Field L] [Algebra k L] (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree)
    (ζ p : Fin 2 → L) (hgen : ∀ ρ : MvPolynomial (Fin 2) k, aeval ζ ρ = 0 → F ∣ ρ) (hne : ζ ≠ p)
    (y w : Fin 2 → k) (hyw : y ≠ w) (h1 : det (cst L y) ζ p = 0) (h3 : det (cst L w) p ζ = 0) : False :=
  lines_differ F hF h2 ζ p hgen hne y w hyw h1 (by rw [det_swap, h3, neg_zero])

/-! ### Irreducibility over extensions -/
omit [Infinite k] in
lemma eval_map_alg {E : Type*} [Field E] [Algebra k E] (v : Fin 2 → k) (F : MvPolynomial (Fin 2) k) :
    eval (fun i => algebraMap k E (v i)) (MvPolynomial.map (algebraMap k E) F) = algebraMap k E (eval v F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, eval_X]

/-- An irreducible curve with infinitely many rational points stays irreducible over every extension. -/
theorem irr_ext (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree)
    (hinf : {v : Fin 2 → k | eval v F = 0}.Infinite) (E : Type*) [Field E] [Algebra k E] :
    Irreducible (MvPolynomial.map (algebraMap k E) F) := by
  have hinj : Function.Injective (algebraMap k E) := (algebraMap k E).injective
  have hmd : (MvPolynomial.map (algebraMap k E) F).totalDegree = F.totalDegree := by
    simp only [totalDegree, support_map_of_injective F hinj]
  have hm0 : MvPolynomial.map (algebraMap k E) F ≠ 0 := fun h => hF.ne_zero (MvPolynomial.map_injective _ hinj (by rw [h, map_zero]))
  -- a polynomial over `E` vanishing at infinitely many rational points of the curve
  have key : ∀ A : MvPolynomial (Fin 2) E, {v : Fin 2 → k | eval v F = 0 ∧ eval (fun i => algebraMap k E (v i)) A = 0}.Infinite →
      MvPolynomial.map (algebraMap k E) F ∣ A := by
    intro A hA
    let b := Module.Free.chooseBasis k E
    -- coordinates
    let Ai : Module.Free.ChooseBasisIndex k E → MvPolynomial (Fin 2) k := fun j => ∑ m ∈ A.support, monomial m (b.repr (coeff m A) j)
    have hAi : ∀ j (v : Fin 2 → k), eval v (Ai j) = b.repr (eval (fun i => algebraMap k E (v i)) A) j := by
      intro j v
      simp only [Ai, map_sum, eval_monomial]
      rw [eval_eq, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      have : coeff m A * ∏ i ∈ m.support, algebraMap k E (v i) ^ m i = (∏ i ∈ m.support, v i ^ m i) • coeff m A := by
        rw [Algebra.smul_def, map_prod, mul_comm]
        simp only [map_pow]
      rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      rfl
    have hdvd : ∀ j, F ∣ Ai j := by
      intro j
      by_contra hnd
      refine hA ((weak_bezout F (Ai j) hF h2 hnd).subset fun v hv => ⟨hv.1, ?_⟩)
      rw [hAi, hv.2, map_zero]; rfl
    let J : Finset (Module.Free.ChooseBasisIndex k E) := A.support.biUnion fun m => (b.repr (coeff m A)).support
    have hsum : A = ∑ j ∈ J, C (b j) * MvPolynomial.map (algebraMap k E) (Ai j) := by
      ext m
      rw [coeff_sum]
      simp only [coeff_C_mul, coeff_map]
      have hc : ∀ j, coeff m (Ai j) = b.repr (coeff m A) j := by
        intro j
        simp only [Ai, coeff_sum, coeff_monomial]
        rw [Finset.sum_ite_eq']
        split_ifs with h
        · rfl
        · rw [notMem_support_iff.1 h]; simp
      simp only [hc]
      conv_lhs => rw [← b.linearCombination_repr (coeff m A)]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      by_cases hm : m ∈ A.support
      · rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem (fun m => (b.repr (coeff m A)).support) hm)]
        · exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, mul_comm]
        · intro j _ hj
          rw [Finsupp.notMem_support_iff.1 hj]; simp
      · rw [notMem_support_iff.1 hm]; simp
    rw [hsum]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (map_dvd _ (hdvd j)) _
  refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · have := ((isUnit_iff_totalDegree_of_isReduced).1 hu).2
    omega
  · have hcov : {v : Fin 2 → k | eval v F = 0} ⊆ {v : Fin 2 → k | eval v F = 0 ∧ eval (fun i => algebraMap k E (v i)) A = 0} ∪
        {v : Fin 2 → k | eval v F = 0 ∧ eval (fun i => algebraMap k E (v i)) B = 0} := by
      intro v hv
      have e : eval (fun i => algebraMap k E (v i)) (MvPolynomial.map (algebraMap k E) F) = 0 := by
        have hv' : eval v F = 0 := hv
        rw [eval_map_alg, hv', map_zero]
      rw [hAB, map_mul, mul_eq_zero] at e
      exact e.imp (fun h => ⟨hv, h⟩) fun h => ⟨hv, h⟩
    have unit_of : ∀ A B : MvPolynomial (Fin 2) E, MvPolynomial.map (algebraMap k E) F = A * B → MvPolynomial.map (algebraMap k E) F ∣ A → IsUnit B := by
      intro A B hAB ⟨G, hG⟩
      have hA0 : A ≠ 0 := fun h => hm0 (by rw [hAB, h, zero_mul])
      refine IsUnit.of_mul_eq_one G ?_
      have : A * (B * G) = A * 1 := by rw [← mul_assoc, ← hAB, ← hG, mul_one]
      exact mul_left_cancel₀ hA0 this
    rcases (Set.infinite_union.1 (hinf.mono hcov)) with h | h
    · exact Or.inr (unit_of A B hAB (key A h))
    · exact Or.inl (unit_of B A (by rw [hAB, mul_comm]) (key B h))

/-! ### A derivation with prescribed value -/
open TensorProduct in
omit [Infinite k] in
theorem exists_deriv [CharZero k] (E : Type*) [Field E] [Algebra k E] (a : E) (ha : Transcendental k a)
    (halg : ∀ x : E, ∃ P : Polynomial (Polynomial k), P.map (Polynomial.aeval a).toRingHom ≠ 0 ∧
      Polynomial.eval₂ (Polynomial.aeval a).toRingHom x P = 0) :
    ∃ δ : Derivation k E E, δ a = 1 := by
  letI alg1 : Algebra (Polynomial k) E := (Polynomial.aeval a).toRingHom.toAlgebra
  have hmap : ∀ p : Polynomial k, algebraMap (Polynomial k) E p = Polynomial.aeval a p := fun p => rfl
  have tow1 : IsScalarTower k (Polynomial k) E := IsScalarTower.of_algebraMap_eq fun c => by rw [hmap]; simp
  have hinj : Function.Injective (algebraMap (Polynomial k) E) := transcendental_iff_injective.1 ha
  have hf : FaithfulSMul (Polynomial k) E := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  letI alg2 : Algebra (FractionRing (Polynomial k)) E := FractionRing.liftAlgebra (Polynomial k) E
  have tow2 : IsScalarTower (Polynomial k) (FractionRing (Polynomial k)) E := FractionRing.isScalarTower_liftAlgebra _ _
  have tow3 : IsScalarTower k (FractionRing (Polynomial k)) E := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k (Polynomial k) E, IsScalarTower.algebraMap_apply (Polynomial k) (FractionRing (Polynomial k)) E,
      ← IsScalarTower.algebraMap_apply k (Polynomial k) (FractionRing (Polynomial k))]
  have hA : Algebra.IsAlgebraic (Polynomial k) E := ⟨fun x => by
    obtain ⟨P, hP, hx⟩ := halg x
    refine ⟨P, fun h => hP (by rw [h, Polynomial.map_zero]), hx⟩⟩
  have hA2 : Algebra.IsAlgebraic (FractionRing (Polynomial k)) E :=
    (IsFractionRing.comap_isAlgebraic_iff (A := Polynomial k)).1 hA
  have cz : CharZero (FractionRing (Polynomial k)) := charZero_of_injective_algebraMap (IsFractionRing.injective (Polynomial k) _)
  have et1 : Algebra.FormallyEtale (Polynomial k) (FractionRing (Polynomial k)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial k))
  have et2 : Algebra.FormallyEtale (FractionRing (Polynomial k)) E := Algebra.FormallyEtale.of_isSeparable _ _
  have et : Algebra.FormallyEtale (Polynomial k) E := Algebra.FormallyEtale.comp (Polynomial k) (FractionRing (Polynomial k)) E
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Polynomial k) E
  let f : E ⊗[Polynomial k] (Ω[Polynomial k⁄k]) →ₗ[E] E :=
    (TensorProduct.AlgebraTensorModule.rid (Polynomial k) E E).toLinearMap ∘ₗ
      TensorProduct.AlgebraTensorModule.lTensor E E (KaehlerDifferential.polynomialEquiv k).toLinearMap
  let g : Ω[E⁄k] →ₗ[E] E := f ∘ₗ e.symm.toLinearMap
  refine ⟨g.compDer (KaehlerDifferential.D k E), ?_⟩
  have haX : a = algebraMap (Polynomial k) E Polynomial.X := by rw [hmap]; simp
  change f (e.symm (KaehlerDifferential.D k E a)) = 1
  rw [haX]
  have := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k (Polynomial k) E Polynomial.X
  rw [this]
  simp [f]

/-! ### A regular digraph cannot be almost a star -/
lemma digraph {R : Type*} [Fintype R] (E : R → R → Prop) (hR : 4 ≤ Fintype.card R)
    (htr : ∀ a b : R, ∃ ρ : R ≃ R, ρ a = b ∧ ∀ c d, E c d ↔ E (ρ c) (ρ d))
    (hne : ∃ c d, E c d) (o e : R) (h : ∀ c d, E c d → c ≠ o → d ≠ o → d = e) : False := by
  have hout : ∀ a b : R, (univ.filter fun d => E a d).card = (univ.filter fun d => E b d).card := by
    intro a b
    obtain ⟨ρ, hρ, hE⟩ := htr a b
    refine Finset.card_bij (fun d _ => ρ d) ?_ (fun _ _ _ _ h => ρ.injective h) ?_
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨mem_univ _, by rw [← hρ]; exact (hE a d).1 hd.2⟩
    · intro d hd
      refine ⟨ρ.symm d, ?_, by simp⟩
      rw [Finset.mem_filter] at hd ⊢
      refine ⟨mem_univ _, (hE _ _).2 ?_⟩
      rw [hρ]; simpa using hd.2
  have hin : ∀ a b : R, (univ.filter fun c => E c a).card = (univ.filter fun c => E c b).card := by
    intro a b
    obtain ⟨ρ, hρ, hE⟩ := htr a b
    refine Finset.card_bij (fun d _ => ρ d) ?_ (fun _ _ _ _ h => ρ.injective h) ?_
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨mem_univ _, by rw [← hρ]; exact (hE d a).1 hd.2⟩
    · intro d hd
      refine ⟨ρ.symm d, ?_, by simp⟩
      rw [Finset.mem_filter] at hd ⊢
      refine ⟨mem_univ _, (hE _ _).2 ?_⟩
      rw [hρ]; simpa using hd.2
  have hdc : ∑ c, (univ.filter fun d => E c d).card = ∑ d, (univ.filter fun c => E c d).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow E
  have hpos : 0 < Fintype.card R := by omega
  have hkl : (univ.filter fun d => E o d).card = (univ.filter fun c => E c o).card := by
    rw [Finset.sum_congr rfl fun c _ => hout c o, Finset.sum_congr rfl fun d _ => hin d o] at hdc
    simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ] at hdc
    exact Nat.eq_of_mul_eq_mul_left hpos hdc
  obtain ⟨c0, d0, h0⟩ := hne
  have hk1 : 1 ≤ (univ.filter fun d => E o d).card := by
    rw [hout o c0]
    exact Finset.card_pos.2 ⟨d0, Finset.mem_filter.2 ⟨mem_univ _, h0⟩⟩
  -- vertices other than `o`, `e`
  have hinj : ∀ j, j ≠ o → j ≠ e → E o j ∧ (univ.filter fun c => E c j).card ≤ 1 := by
    intro j hjo hje
    have hsub : (univ.filter fun c => E c j) ⊆ {o} := by
      intro c hc
      rw [Finset.mem_singleton]
      by_contra hco
      exact hje (h c j (Finset.mem_filter.1 hc).2 hco hjo)
    have hcard : 1 ≤ (univ.filter fun c => E c j).card := by rw [hin j o, ← hkl]; exact hk1
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < (univ.filter fun c => E c j).card)
    have hco : c = o := Finset.mem_singleton.1 (hsub hc)
    exact ⟨hco ▸ (Finset.mem_filter.1 hc).2, (Finset.card_le_card hsub).trans (by simp)⟩
  have h2 : 2 ≤ ((univ : Finset R) \ {o, e}).card := by
    have := Finset.le_card_sdiff ({o, e} : Finset R) univ
    have h3 : ({o, e} : Finset R).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at this
    omega
  have hmem : ∀ j ∈ (univ : Finset R) \ {o, e}, j ≠ o ∧ j ≠ e := by
    intro j hj
    have := (Finset.mem_sdiff.1 hj).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  have hge : 2 ≤ (univ.filter fun d => E o d).card := h2.trans (Finset.card_le_card fun j hj => by
    obtain ⟨a, b⟩ := hmem j hj
    exact Finset.mem_filter.2 ⟨mem_univ _, (hinj j a b).1⟩)
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (by omega : 0 < ((univ : Finset R) \ {o, e}).card)
  obtain ⟨a, b⟩ := hmem j hj
  have := (hinj j a b).2
  rw [hin j o, ← hkl] at this
  omega

/-! ### Constants of a derivation -/
omit [Infinite k] in
lemma const_root [CharZero k] {L : Type*} [Field L] [Algebra k L] (δ : Derivation k L L) (f : Polynomial L) (hf : f ≠ 0)
    (hc : ∀ i, δ (f.coeff i) = 0) (x : L) (hx : f.eval x = 0) : δ x = 0 := by
  have cz : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  induction' hn : f.natDegree using Nat.strong_induction_on with n ih generalizing f
  by_cases hn0 : f.natDegree = 0
  · have : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn0
    rw [this, Polynomial.eval_C] at hx
    rw [this, hx, map_zero] at hf
    exact absurd rfl hf
  · by_contra hd
    have h1 : δ (f.eval x) = f.derivative.eval x * δ x := by
      rw [Polynomial.eval_eq_sum_range, map_sum, Polynomial.derivative_eval, Polynomial.sum_over_range' _ _ (f.natDegree + 1) (Nat.lt_succ_self _),
        Finset.sum_mul]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Derivation.leibniz, hc, smul_zero, add_zero, Derivation.leibniz_pow]
        simp only [smul_eq_mul, nsmul_eq_mul]; ring
      · intro i; simp
    rw [hx, map_zero] at h1
    have h2 := (mul_eq_zero.1 h1.symm).resolve_right hd
    have hd0 : f.derivative ≠ 0 := fun h => by
      have := Polynomial.natDegree_eq_zero_of_derivative_eq_zero h
      omega
    refine hd (ih f.derivative.natDegree (hn ▸ Polynomial.natDegree_derivative_lt hn0) f.derivative hd0 (fun i => ?_) h2 rfl)
    · rw [Polynomial.coeff_derivative, Derivation.leibniz, hc, smul_zero, add_zero]
      have : δ ((i : L) + 1) = 0 := by
        have : ((i : L) + 1) = ((i + 1 : ℕ) : L) := by push_cast; ring
        rw [this, Derivation.map_natCast]
      rw [this, smul_zero]

omit [Infinite k] in
lemma alg_const [CharZero k] {L : Type*} [Field L] [Algebra k L] (δ : Derivation k L L) (x : L) (hx : IsAlgebraic k x) : δ x = 0 := by
  obtain ⟨p, hp, hp'⟩ := hx
  refine const_root δ (p.map (algebraMap k L)) ?_ (fun i => ?_) x ?_
  · exact (Polynomial.map_ne_zero_iff (algebraMap k L).injective).2 hp
  · rw [Polynomial.coeff_map, Derivation.map_algebraMap]
  · rw [Polynomial.eval_map_algebraMap]; exact hp'

/-! ### Motion of a point on a line through a constant point -/
/-- gradient of `F` at `x` in direction `d` -/
noncomputable def grd {L : Type*} [Field L] [Algebra k L] (F : MvPolynomial (Fin 2) k) (x d : Fin 2 → L) : L :=
  aeval x (pderiv 0 F) * d 0 + aeval x (pderiv 1 F) * d 1

omit [Infinite k] in
/-- along a line through the constant point `c`, the speeds of two points of the curve are related -/
lemma motion {L : Type*} [Field L] [Algebra k L] (δ : Derivation k L L) (F : MvPolynomial (Fin 2) k)
    (x q : Fin 2 → L) (c : Fin 2 → k) (hx : aeval x F = 0) (hq : aeval q F = 0) (hcol : det (cst L c) x q = 0)
    (hxc : x 0 ≠ algebraMap k L (c 0)) (hqc : q 0 ≠ algebraMap k L (c 0)) :
    δ (x 0) * grd F x (fun i => q i - x i) * aeval q (pderiv 1 F) * (q 0 - algebraMap k L (c 0)) =
      δ (q 0) * grd F q (fun i => q i - x i) * aeval x (pderiv 1 F) * (x 0 - algebraMap k L (c 0)) := by
  have c1 := chain δ x F
  have c2 := chain δ q F
  rw [hx, map_zero] at c1
  rw [hq, map_zero] at c2
  have h := hcol
  simp only [det, cst] at h
  have hd := congrArg δ h
  simp only [map_sub, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, map_zero, sub_zero] at hd
  simp only [grd]
  set A := algebraMap k L (c 0)
  set B := algebraMap k L (c 1)
  set p0 := aeval x (pderiv 0 F)
  set p1 := aeval x (pderiv 1 F)
  set r0 := aeval q (pderiv 0 F)
  set r1 := aeval q (pderiv 1 F)
  have hA : x 0 - A ≠ 0 := sub_ne_zero.2 hxc
  have hB : q 0 - A ≠ 0 := sub_ne_zero.2 hqc
  -- slope
  obtain ⟨m, hm⟩ : ∃ m, x 1 - B = m * (x 0 - A) := ⟨(x 1 - B) / (x 0 - A), by field_simp⟩
  have hm2 : q 1 - B = m * (q 0 - A) := by
    refine mul_left_cancel₀ hA ?_
    linear_combination h + (q 0 - A) * hm
  have e1 : x 1 = B + m * (x 0 - A) := by linear_combination hm
  have e2 : q 1 = B + m * (q 0 - A) := by linear_combination hm2
  have d1 : δ (x 1) = m * δ (x 0) + (x 0 - A) * δ m := by
    have := congrArg δ e1
    simp only [map_add, map_sub, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, A, B, sub_zero, zero_add] at this
    exact this
  have d2 : δ (q 1) = m * δ (q 0) + (q 0 - A) * δ m := by
    have := congrArg δ e2
    simp only [map_add, map_sub, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, A, B, sub_zero, zero_add] at this
    exact this
  rw [d1] at c1
  rw [d2] at c2
  rw [e1, e2]
  linear_combination (-(r1 * (q 0 - A) * (q 0 - x 0))) * c1 + (p1 * (x 0 - A) * (q 0 - x 0)) * c2

omit [Infinite k] in
/-- the identity (★) -/
theorem star {L : Type*} [Field L] [Algebra k L] (δ : Derivation k L L) (F : MvPolynomial (Fin 2) k)
    (x x' q : Fin 2 → L) (c c' : Fin 2 → k) (hx : aeval x F = 0) (hx' : aeval x' F = 0) (hq : aeval q F = 0)
    (hcol : det (cst L c) x q = 0) (hcol' : det (cst L c') x' q = 0)
    (hxc : x 0 ≠ algebraMap k L (c 0)) (hqc : q 0 ≠ algebraMap k L (c 0))
    (hxc' : x' 0 ≠ algebraMap k L (c' 0)) (hqc' : q 0 ≠ algebraMap k L (c' 0))
    (hFq : aeval q (pderiv 1 F) ≠ 0) (hδ : δ (q 0) ≠ 0) :
    δ (x 0) * aeval x' (pderiv 1 F) * grd F x (fun i => q i - x i) * grd F q (fun i => q i - x' i) *
        (q 0 - algebraMap k L (c 0)) * (x' 0 - algebraMap k L (c' 0)) =
      δ (x' 0) * aeval x (pderiv 1 F) * grd F x' (fun i => q i - x' i) * grd F q (fun i => q i - x i) *
        (q 0 - algebraMap k L (c' 0)) * (x 0 - algebraMap k L (c 0)) := by
  have m1 := motion δ F x q c hx hq hcol hxc hqc
  have m2 := motion δ F x' q c' hx' hq hcol' hxc' hqc'
  refine mul_left_cancel₀ (mul_ne_zero hFq hδ) ?_
  linear_combination (δ (q 0) * aeval x' (pderiv 1 F) * grd F q (fun i => q i - x' i) * (x' 0 - algebraMap k L (c' 0))) * m1
    - (δ (q 0) * aeval x (pderiv 1 F) * grd F q (fun i => q i - x i) * (x 0 - algebraMap k L (c 0))) * m2

/-! ### Degree on a line -/
/-- top form as a polynomial in the slope -/
noncomputable def topF (F : MvPolynomial (Fin 2) k) : Polynomial k :=
  ∑ μ ∈ F.support.filter (fun μ => μ 0 + μ 1 = F.totalDegree), Polynomial.C (coeff μ F) * Polynomial.X ^ (μ 1)

omit [Infinite k] in
lemma sum_fin2 (μ : Fin 2 →₀ ℕ) : (μ.sum fun _ e => e) = μ 0 + μ 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

omit [Infinite k] in
lemma mu_deg (F : MvPolynomial (Fin 2) k) (μ : Fin 2 →₀ ℕ) (h : μ ∈ F.support) : μ 0 + μ 1 ≤ F.totalDegree := by
  rw [← sum_fin2]; exact le_totalDegree h

omit [Infinite k] in
lemma topF_ne (F : MvPolynomial (Fin 2) k) (hF : F ≠ 0) : topF F ≠ 0 := by
  obtain ⟨μ, hμ, hd⟩ := Finset.exists_mem_eq_sup F.support (support_nonempty.2 hF) (fun s => s.sum fun _ e => e)
  have hd' : μ 0 + μ 1 = F.totalDegree := by rw [← sum_fin2, totalDegree, hd]
  intro h0
  have := congrArg (fun p => p.coeff (μ 1)) h0
  simp only [topF, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single μ] at this
  · rw [if_pos rfl] at this
    exact (mem_support_iff.1 hμ) this
  · intro ν hν hne
    rw [if_neg]
    intro h1
    apply hne
    have h2 := (Finset.mem_filter.1 hν).2
    ext i; fin_cases i
    · change ν 0 = μ 0; omega
    · exact h1.symm
  · intro hn
    exact absurd (Finset.mem_filter.2 ⟨hμ, hd'⟩) hn

omit [Infinite k] in
lemma lineP_sum {L : Type*} [Field L] [Algebra k L] (F : MvPolynomial (Fin 2) k) (m c : L) :
    lineP F m c = ∑ μ ∈ F.support, Polynomial.C (algebraMap k L (coeff μ F)) * (Polynomial.X ^ (μ 0) * (Polynomial.C m * Polynomial.X + Polynomial.C c) ^ (μ 1)) := by
  rw [lineP, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Fin.prod_univ_two]
  simp [Polynomial.algebraMap_apply]

omit [Infinite k] in
lemma lineP_natDegree {L : Type*} [Field L] [Algebra k L] (F : MvPolynomial (Fin 2) k) (m c : L) : (lineP F m c).natDegree ≤ F.totalDegree := by
  rw [lineP_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun μ hμ => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_mul_le).trans ?_)
  have h1 : (Polynomial.X ^ (μ 0) : Polynomial L).natDegree ≤ μ 0 := Polynomial.natDegree_X_pow_le _
  have h2 : ((Polynomial.C m * Polynomial.X + Polynomial.C c) ^ (μ 1) : Polynomial L).natDegree ≤ μ 1 := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have : (Polynomial.C m * Polynomial.X + Polynomial.C c : Polynomial L).natDegree ≤ 1 := by compute_degree
    calc _ ≤ μ 1 * 1 := Nat.mul_le_mul_left _ this
      _ = μ 1 := mul_one _
  have := mu_deg F μ hμ
  omega

omit [Infinite k] in
lemma lineP_top {L : Type*} [Field L] [Algebra k L] (F : MvPolynomial (Fin 2) k) (m c : L) :
    (lineP F m c).coeff F.totalDegree = Polynomial.aeval m (topF F) := by
  rw [lineP_sum, Polynomial.finset_sum_coeff, topF, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [Polynomial.coeff_C_mul]
  have hd := mu_deg F μ hμ
  have hlin : (Polynomial.C m * Polynomial.X + Polynomial.C c : Polynomial L).natDegree ≤ 1 := by compute_degree
  have hp : ((Polynomial.C m * Polynomial.X + Polynomial.C c) ^ (μ 1) : Polynomial L).natDegree ≤ μ 1 :=
    (Polynomial.natDegree_pow_le).trans (by calc _ ≤ μ 1 * 1 := Nat.mul_le_mul_left _ hlin
                                              _ = μ 1 := mul_one _)
  rw [Polynomial.coeff_X_pow_mul', if_pos (by omega)]
  split_ifs with h
  · have e : F.totalDegree - μ 0 = μ 1 := by omega
    rw [e]
    have := Polynomial.coeff_pow_of_natDegree_le hlin (m := μ 1)
    rw [mul_one] at this
    rw [this]
    simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

/-! ### The tangent at a generic point -/
lemma bez_coord {L : Type*} [Field L] [Algebra k L] (F P : MvPolynomial (Fin 2) k) (hF : Irreducible F) (hnd : ¬ F ∣ P)
    (x : Fin 2 → L) (hx : aeval x F = 0) (hP : aeval x P = 0) : IsAlgebraic k (x 1) := by
  obtain ⟨r, hr, a, b, hab⟩ := bez (finSuccEquiv k 1 F) (finSuccEquiv k 1 P)
    ((MulEquiv.irreducible_iff (finSuccEquiv k 1)).mpr hF)
    (fun h => hnd ((map_dvd_iff (finSuccEquiv k 1)).mp h))
  have h1 := congrArg (finSuccEquiv k 1).symm hab
  rw [map_add, map_mul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at h1
  have h2 : (finSuccEquiv k 1).symm (Polynomial.C r) = rename Fin.succ r := by
    rw [AlgEquiv.symm_apply_eq]
    have : (finSuccEquiv k 1).toAlgHom.comp (rename Fin.succ) = (IsScalarTower.toAlgHom k (MvPolynomial (Fin 1) k) (Polynomial (MvPolynomial (Fin 1) k))) :=
      MvPolynomial.algHom_ext fun i => by simp [finSuccEquiv_X_succ, Polynomial.algebraMap_apply]
    exact (congrArg (fun φ : MvPolynomial (Fin 1) k →ₐ[k] _ => φ r) this).symm
  rw [h2] at h1
  have h3 := congrArg (aeval x) h1
  rw [map_add, map_mul, map_mul, hx, hP, zero_mul, zero_mul, add_zero, aeval_rename] at h3
  refine ⟨aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial k)) r, fun h => hr ?_, ?_⟩
  · have e : ((aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial k))) : MvPolynomial (Fin 1) k →ₐ[k] Polynomial k) =
        (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toAlgHom := MvPolynomial.algHom_ext fun i => by simp
    rw [e] at h
    exact (map_eq_zero_iff _ (MvPolynomial.uniqueAlgEquiv k (Fin 1)).injective).1 h
  · have e : (Polynomial.aeval (x 1)).comp (aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial k)) : MvPolynomial (Fin 1) k →ₐ[k] Polynomial k) = aeval (x ∘ Fin.succ) :=
      MvPolynomial.algHom_ext fun i => by fin_cases i; simp
    have := congrArg (fun φ : MvPolynomial (Fin 1) k →ₐ[k] L => φ r) e
    simp only [AlgHom.comp_apply] at this
    rw [this, ← h3]

omit [Infinite k] in
lemma aeval_eval_map {L : Type*} [Field L] [Algebra k L] (x : Fin 2 → L) (F : MvPolynomial (Fin 2) k) :
    aeval x F = eval x (MvPolynomial.map (algebraMap k L) F) := by
  rw [eval_map]; rfl

/-- no line of any extension lies on the curve -/
lemma lineP_ne {L : Type*} [Field L] [Algebra k L] (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree)
    (hinf : {v : Fin 2 → k | eval v F = 0}.Infinite) (m c : L) : lineP F m c ≠ 0 := by
  intro h
  have : Infinite L := Infinite.of_injective _ (algebraMap k L).injective
  have hirr := irr_ext F hF h2 hinf L
  have hd : 2 ≤ (MvPolynomial.map (algebraMap k L) F).totalDegree := by
    have : (MvPolynomial.map (algebraMap k L) F).totalDegree = F.totalDegree := by
      simp only [totalDegree, support_map_of_injective F (algebraMap k L).injective]
    omega
  refine no_line _ hirr hd ![0, c] ![1, m + c] (fun h => by have := congrFun h 0; simp at this) fun s => ?_
  rw [← aeval_eval_map]
  have : pt ![0, c] ![1, m + c] s = ![s, m * s + c] := by
    ext i; fin_cases i
    · simp [pt]
    · simp [pt]; ring
  rw [this, ← lineP_eval, h, Polynomial.eval_zero]

lemma horiz_ne {L : Type*} [Field L] [Algebra k L] (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree)
    (hinf : {v : Fin 2 → k | eval v F = 0}.Infinite) (c : L) :
    (aeval ![Polynomial.X, Polynomial.C c] F : Polynomial L) ≠ 0 := by
  have := lineP_ne (L := L) F hF h2 hinf 0 c
  simpa [lineP] using this

omit [Infinite k] in
/-- substituting polynomials with constant coefficients -/
lemma aeval_const {L : Type*} [Field L] [Algebra k L] (δ : Derivation k L L) (f : Fin 2 → Polynomial L)
    (hf : ∀ j i, δ ((f j).coeff i) = 0) (F : MvPolynomial (Fin 2) k) : ∀ i, δ ((aeval f F).coeff i) = 0 := by
  have hmul : ∀ p q : Polynomial L, (∀ i, δ (p.coeff i) = 0) → (∀ i, δ (q.coeff i) = 0) → ∀ i, δ ((p * q).coeff i) = 0 := by
    intro p q hp hq i
    rw [Polynomial.coeff_mul, map_sum]
    refine Finset.sum_eq_zero fun ij _ => ?_
    rw [Derivation.leibniz, hp, hq, smul_zero, smul_zero, add_zero]
  induction F using MvPolynomial.induction_on with
  | C a =>
    intro i
    rw [aeval_C, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split_ifs
    · rw [Derivation.map_algebraMap]
    · rw [map_zero]
  | add p q hp hq => intro i; rw [map_add, Polynomial.coeff_add, map_add, hp, hq, add_zero]
  | mul_X p j hp => rw [map_mul, aeval_X]; exact hmul _ _ hp (hf j)

/-- **Generic tangent.** -/
theorem tangent [CharZero k] {L : Type*} [Field L] [Algebra k L] (δ : Derivation k L L)
    (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree)
    (hinf : {v : Fin 2 → k | eval v F = 0}.Infinite) (x : Fin 2 → L) (hx : aeval x F = 0)
    (hδ : δ (x 0) ≠ 0) (hFv : aeval x (pderiv 1 F) ≠ 0) :
    ∃ t : L, aeval x (pderiv 0 F) + t * aeval x (pderiv 1 F) = 0 ∧ δ t ≠ 0 ∧ δ (x 1) = t * δ (x 0) ∧
      (∀ u : L, (lineP F t (x 1 - t * x 0)).eval u = 0 → (Polynomial.derivative (lineP F t (x 1 - t * x 0))).eval u = 0 → u = x 0) ∧
      (Polynomial.derivative (Polynomial.derivative (lineP F t (x 1 - t * x 0)))).eval (x 0) ≠ 0 := by
  obtain ⟨t, ht⟩ : ∃ t, aeval x (pderiv 0 F) + t * aeval x (pderiv 1 F) = 0 := by
    refine ⟨-(aeval x (pderiv 0 F)) / aeval x (pderiv 1 F), ?_⟩
    field_simp; ring
  have hch := chain δ x F
  rw [hx, map_zero] at hch
  have hb : δ (x 1) = t * δ (x 0) := by
    refine mul_left_cancel₀ hFv ?_
    linear_combination -hch - δ (x 0) * ht
  set c := x 1 - t * x 0
  have hxc : x = ![x 0, t * x 0 + c] := by
    ext i; fin_cases i
    · rfl
    · simp [c]
  have hc : δ c = -(x 0 * δ t) := by
    simp only [c, map_sub, Derivation.leibniz, smul_eq_mul, hb]; ring
  have hfa : (lineP F t c).eval (x 0) = 0 := by rw [lineP_eval, ← hxc]; exact hx
  have hdt : δ t ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero] at hc
    refine hδ (const_root δ (lineP F t c) (lineP_ne F hF h2 hinf t c) (fun i => ?_) (x 0) hfa)
    refine aeval_const δ _ (fun j i => ?_) F i
    fin_cases j
    · change δ ((Polynomial.X : Polynomial L).coeff i) = 0
      rw [Polynomial.coeff_X]; split_ifs <;> simp
    · change δ ((Polynomial.C t * Polynomial.X + Polynomial.C c).coeff i) = 0
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      split_ifs <;> simp [h0, hc]
  refine ⟨t, ht, hdt, hb, fun u hu hu' => ?_, fun h => ?_⟩
  · by_contra hne
    set r : Fin 2 → L := ![u, t * u + c]
    have hr : aeval r F = 0 := by rw [← lineP_eval]; exact hu
    rw [lineP_deriv] at hu'
    have hu' : aeval r (pderiv 0 F) + t * aeval r (pderiv 1 F) = 0 := hu'
    have hcr := chain δ r F
    rw [hr, map_zero] at hcr
    have d1 : δ (r 1) = t * δ (r 0) + (u - x 0) * δ t := by
      simp only [r, Matrix.cons_val_one, Matrix.cons_val_zero, map_add, Derivation.leibniz, smul_eq_mul, hc]; ring
    rw [d1] at hcr
    have hv : aeval r (pderiv 1 F) = 0 := by
      have : aeval r (pderiv 1 F) * ((u - x 0) * δ t) = 0 := by linear_combination -hcr - δ (r 0) * hu'
      exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero (sub_ne_zero.2 hne) hdt)
    have hndv : ¬ F ∣ pderiv 1 F := by
      rintro ⟨g, hg⟩
      apply hFv
      rw [hg, map_mul, hx, zero_mul]
    have hr1 : δ (r 1) = 0 := alg_const δ _ (bez_coord F _ hF hndv r hr hv)
    have hr0 : δ (r 0) = 0 := by
      refine const_root δ (aeval ![Polynomial.X, Polynomial.C (r 1)] F) (horiz_ne F hF h2 hinf (r 1)) (fun i => ?_) (r 0) ?_
      · refine aeval_const δ _ (fun j i => ?_) F i
        fin_cases j
        · change δ ((Polynomial.X : Polynomial L).coeff i) = 0
          rw [Polynomial.coeff_X]; split_ifs <;> simp
        · change δ ((Polynomial.C (r 1)).coeff i) = 0
          rw [Polynomial.coeff_C]
          split_ifs <;> simp [hr1]
      · have e : ((aeval ![Polynomial.X, Polynomial.C (r 1)] F : Polynomial L)) = lineP F 0 (r 1) := by simp [lineP]
        rw [e, lineP_eval]
        have : ![r 0, 0 * r 0 + r 1] = r := by
          ext i; fin_cases i <;> simp [r]
        rw [this]; exact hr
    rw [hr1, hr0, mul_zero, zero_add] at d1
    exact mul_ne_zero (sub_ne_zero.2 hne) hdt d1.symm
  · have hd2 : (Polynomial.derivative (Polynomial.derivative (lineP F t c))).eval (x 0) =
        (aeval x (pderiv 0 (pderiv 0 F)) + t * aeval x (pderiv 1 (pderiv 0 F))) +
        t * (aeval x (pderiv 0 (pderiv 1 F)) + t * aeval x (pderiv 1 (pderiv 1 F))) := by
      have hder : Polynomial.derivative (lineP F t c) = lineP (pderiv 0 F) t c + Polynomial.C t * lineP (pderiv 1 F) t c := by
        have : Infinite L := Infinite.of_injective _ (algebraMap k L).injective
        refine Polynomial.funext fun s => ?_
        rw [lineP_deriv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, lineP_eval, lineP_eval]
      rw [hder, Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        lineP_deriv, lineP_deriv, ← hxc]
    rw [hd2] at h
    have hh := congrArg δ ht
    simp only [map_add, Derivation.leibniz, smul_eq_mul, map_zero] at hh
    rw [chain δ x (pderiv 0 F), chain δ x (pderiv 1 F), hb] at hh
    have : aeval x (pderiv 1 F) * δ t = 0 := by linear_combination hh - δ (x 0) * h
    exact mul_ne_zero hFv hdt this

/-! ### Specialization by a valuation -/
section Val
variable {M Γ : Type*} [Field M] [LinearOrderedCommGroupWithZero Γ] (v : Valuation M Γ)

lemma v_mul_le {x y : M} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
lemma v_mul_lt {x y : M} (hx : v x < 1) (hy : v y ≤ 1) : v (x * y) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le hx hy
lemma v_add_le {x y : M} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x + y) ≤ 1 := (v.map_add x y).trans (max_le hx hy)
lemma v_add_lt {x y : M} (hx : v x < 1) (hy : v y < 1) : v (x + y) < 1 := (v.map_add x y).trans_lt (max_lt hx hy)
lemma v_sub_le {x y : M} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x - y) ≤ 1 := (v.map_sub x y).trans (max_le hx hy)
lemma v_sub_lt {x y : M} (hx : v x < 1) (hy : v y < 1) : v (x - y) < 1 := (v.map_sub x y).trans_lt (max_lt hx hy)
lemma v_le_of_cong {x y : M} (h : v (x - y) < 1) (hy : v y ≤ 1) : v x ≤ 1 := by
  have : x = (x - y) + y := by ring
  rw [this]; exact v_add_le v h.le hy
lemma v_lt_of_cong {x y : M} (h : v (x - y) < 1) (hy : v y < 1) : v x < 1 := by
  have : x = (x - y) + y := by ring
  rw [this]; exact v_add_lt v h hy
lemma v_one_of_cong {x y : M} (h : v (x - y) < 1) (hy : v y = 1) : v x = 1 := by
  refine le_antisymm (v_le_of_cong v h hy.le) (not_lt.1 fun hx => ?_)
  have : v (y - x) < 1 := by rw [v.map_sub_swap]; exact h
  exact absurd (v_lt_of_cong v this hx) (by rw [hy]; exact lt_irrefl _)

variable [Algebra k M]

omit [Infinite k] in
/-- congruent points have congruent values -/
lemma v_aeval (hk : ∀ c : k, v (algebraMap k M c) ≤ 1) (P : MvPolynomial (Fin 2) k) (x y : Fin 2 → M)
    (hy : ∀ i, v (y i) ≤ 1) (hxy : ∀ i, v (x i - y i) < 1) : v (aeval y P) ≤ 1 ∧ v (aeval x P - aeval y P) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, sub_self, map_zero]; exact ⟨hk a, zero_lt_one⟩
  | add p q hp hq =>
    simp only [map_add]
    refine ⟨v_add_le v hp.1 hq.1, ?_⟩
    have : aeval x p + aeval x q - (aeval y p + aeval y q) = (aeval x p - aeval y p) + (aeval x q - aeval y q) := by ring
    rw [this]; exact v_add_lt v hp.2 hq.2
  | mul_X p i hp =>
    have ey : aeval y (p * X i) = aeval y p * y i := by rw [map_mul, aeval_X]
    have ex : aeval x (p * X i) = aeval x p * x i := by rw [map_mul, aeval_X]
    rw [ey, ex]
    refine ⟨v_mul_le v hp.1 (hy i), ?_⟩
    have : aeval x p * x i - aeval y p * y i = (aeval x p - aeval y p) * x i + (x i - y i) * aeval y p := by ring
    rw [this]
    exact v_add_lt v (v_mul_lt v hp.2 (v_le_of_cong v (hxy i) (hy i))) (v_mul_lt v (hxy i) hp.1)

/-- polynomials with integral coefficients -/
def Int' (p : Polynomial M) : Prop := ∀ i, v (p.coeff i) ≤ 1

lemma int_eval {p : Polynomial M} (hp : Int' v p) {u : M} (hu : v u ≤ 1) : v (p.eval u) ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine v.map_sum_le fun i _ => v_mul_le v (hp i) ?_
  rw [map_pow]; exact pow_le_one' hu i

lemma int_mul {p q : Polynomial M} (hp : Int' v p) (hq : Int' v q) : Int' v (p * q) := by
  intro i
  rw [Polynomial.coeff_mul]
  exact v.map_sum_le fun j _ => v_mul_le v (hp _) (hq _)

lemma int_add {p q : Polynomial M} (hp : Int' v p) (hq : Int' v q) : Int' v (p + q) := fun i => by
  rw [Polynomial.coeff_add]; exact v_add_le v (hp i) (hq i)

lemma int_C {c : M} (hc : v c ≤ 1) : Int' v (Polynomial.C c) := fun i => by
  rw [Polynomial.coeff_C]; split_ifs
  · exact hc
  · rw [map_zero]; exact zero_le_one

lemma int_X : Int' v (Polynomial.X : Polynomial M) := fun i => by
  rw [Polynomial.coeff_X]; split_ifs
  · rw [map_one]
  · rw [map_zero]; exact zero_le_one

lemma int_deriv {p : Polynomial M} (hp : Int' v p) : Int' v (Polynomial.derivative p) := fun i => by
  rw [Polynomial.coeff_derivative]
  refine v_mul_le v (hp _) ?_
  have : ((i : M) + 1) = ((i + 1 : ℕ) : M) := by push_cast; ring
  rw [this]
  generalize i + 1 = n
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact v_add_le v ih (by rw [map_one])

omit [Infinite k] in
lemma int_aeval (hk : ∀ c : k, v (algebraMap k M c) ≤ 1) (f : Fin 2 → Polynomial M) (hf : ∀ i, Int' v (f i)) (P : MvPolynomial (Fin 2) k) :
    Int' v (aeval f P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, Polynomial.algebraMap_apply]; exact int_C v (hk a)
  | add p q hp hq => rw [map_add]; exact int_add v hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact int_mul v hp (hf i)

/-- division by a linear factor keeps coefficients integral -/
lemma int_div {p : Polynomial M} (hp : Int' v p) {r : M} (hr : v r ≤ 1) (h0 : p.eval r = 0) :
    ∃ g, Int' v g ∧ p = (Polynomial.X - Polynomial.C r) * g := by
  let T : Subring M := v.integer
  let p' : Polynomial T := p.toSubring T (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Polynomial.mem_coeffs_iff.1 (Finset.mem_coe.1 hx)
    exact hp i)
  have hp' : p'.map T.subtype = p := by
    ext i
    rw [Polynomial.coeff_map]
    exact Polynomial.coeff_toSubring _ _ _
  let r' : T := ⟨r, hr⟩
  have hroot : p'.IsRoot r' := by
    apply Subtype.ext
    have : ((p'.eval r' : T) : M) = p.eval r := by
      rw [← hp']
      exact (Polynomial.eval_map_apply T.subtype r').symm
    rw [this, h0]; rfl
  obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.2 hroot
  refine ⟨g.map T.subtype, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact (g.coeff i).2
  · rw [← hp', hg, Polynomial.map_mul]
    simp [r']

/-- a root of a polynomial with unit leading coefficient is integral -/
lemma root_int {p : Polynomial M} (hp : Int' v p) (d : ℕ) (hd : p.natDegree ≤ d) (hd0 : 0 < d) (hl : v (p.coeff d) = 1) {u : M}
    (hu : p.eval u = 0) : v u ≤ 1 := by
  by_contra hc
  push Not at hc
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_range_succ] at hu
  have h1 : p.coeff d * u ^ d = - ∑ i ∈ Finset.range d, p.coeff i * u ^ i := by linear_combination hu
  have h2 : v (p.coeff d * u ^ d) ≤ v u ^ (d - 1) := by
    rw [h1, Valuation.map_neg]
    refine v.map_sum_le fun i hi => ?_
    rw [map_mul, map_pow]
    have : v u ^ i ≤ v u ^ (d - 1) := pow_le_pow_right₀ hc.le (by have := Finset.mem_range.1 hi; omega)
    exact (mul_le_mul' (hp i) le_rfl).trans (by rw [one_mul]; exact this)
  rw [map_mul, hl, one_mul, map_pow] at h2
  exact absurd h2 (not_le.2 (pow_lt_pow_right₀ hc (by omega)))

/-- the bound on the second factor -/
lemma theta {p : Polynomial M} (hp : Int' v p) {σ : M} (h1 : p.eval 1 = 0) (hσ : p.eval σ = 0) (hne : σ ≠ 1) :
    v ((Polynomial.derivative p).eval 1 * σ) ≤ v (1 - σ) := by
  rcases le_or_gt (v σ) 1 with h | h
  · obtain ⟨g, hg, hpg⟩ := int_div v hp (by rw [map_one]) h1
    have hgσ : g.eval σ = 0 := by
      rw [hpg] at hσ
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hσ
      exact (mul_eq_zero.1 hσ).resolve_left (sub_ne_zero.2 hne)
    obtain ⟨r, hr, hgr⟩ := int_div v hg h hgσ
    have e : (Polynomial.derivative p).eval 1 = (1 - σ) * r.eval 1 := by
      rw [hpg, hgr]; simp [Polynomial.derivative_mul]
    rw [e, mul_assoc, map_mul]
    exact mul_le_of_le_one_right' (v_mul_le v (int_eval v hr (by rw [map_one])) h)
  · have : v (1 - σ) = v σ := by
      rw [v.map_sub_swap]
      have h1 : v (σ + (-1)) = v σ := v.map_add_eq_of_lt_left (by rw [Valuation.map_neg, map_one]; exact h)
      rw [sub_eq_add_neg]; exact h1
    rw [this, map_mul]
    exact mul_le_of_le_one_left' (int_eval v (int_deriv v hp) (by rw [map_one]))
end Val

/-! ### The edge bound -/
section Edge
variable {Ω M Γ : Type*} [Field Ω] [Field M] [LinearOrderedCommGroupWithZero Γ] (v : Valuation M Γ)
  [Algebra k Ω] [Algebra k M] [Algebra Ω M] [IsScalarTower k Ω M]

omit [Infinite k] [Algebra k M] [Algebra k Ω] [IsScalarTower k Ω M] in
lemma v_unit (hΩ : ∀ ω : Ω, v (algebraMap Ω M ω) ≤ 1) {ω : Ω} (h : ω ≠ 0) : v (algebraMap Ω M ω) = 1 := by
  refine le_antisymm (hΩ ω) ?_
  have h1 : v (algebraMap Ω M ω) * v (algebraMap Ω M ω⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ h, map_one, map_one]
  by_contra hlt
  push Not at hlt
  have := mul_lt_one_of_lt_of_le hlt (hΩ ω⁻¹)
  rw [h1] at this
  exact lt_irrefl _ this

omit [Infinite k] in
/-- a root on the moving line specializes to a root on the limit line -/
lemma spec_root [IsAlgClosed Ω] (hΩ : ∀ ω : Ω, v (algebraMap Ω M ω) ≤ 1) (F : MvPolynomial (Fin 2) k) (x : Fin 2 → Ω) (t : Ω) (m : M)
    (hm : v (m - algebraMap Ω M t) < 1) (hne : lineP F t (x 1 - t * x 0) ≠ 0) (u : M) (hu : v u ≤ 1)
    (hr : (lineP F m (algebraMap Ω M (x 1) - m * algebraMap Ω M (x 0))).eval u = 0) :
    ∃ s : Ω, v (u - algebraMap Ω M s) < 1 ∧ (lineP F t (x 1 - t * x 0)).eval s = 0 := by
  have hk : ∀ c : k, v (algebraMap k M c) ≤ 1 := fun c => by rw [IsScalarTower.algebraMap_apply k Ω M]; exact hΩ _
  set f := lineP F t (x 1 - t * x 0)
  -- value of `f` at `u`
  have hfu : v ((f.map (algebraMap Ω M)).eval u) < 1 := by
    have e : (f.map (algebraMap Ω M)).eval u = aeval ![u, algebraMap Ω M t * u + algebraMap Ω M (x 1 - t * x 0)] F := by
      rw [← lineP_eval]
      congr 1
      simp only [f, lineP]
      have : (Polynomial.mapAlgHom (IsScalarTower.toAlgHom k Ω M)).comp (aeval ![Polynomial.X, Polynomial.C t * Polynomial.X + Polynomial.C (x 1 - t * x 0)])
          = aeval ![Polynomial.X, Polynomial.C (algebraMap Ω M t) * Polynomial.X + Polynomial.C (algebraMap Ω M (x 1 - t * x 0))] := by
        refine MvPolynomial.algHom_ext fun i => ?_
        fin_cases i <;> simp
      exact congrArg (fun φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial M => φ F) this
    rw [e]
    rw [lineP_eval] at hr
    have := (v_aeval v hk F ![u, m * u + (algebraMap Ω M (x 1) - m * algebraMap Ω M (x 0))]
      ![u, algebraMap Ω M t * u + algebraMap Ω M (x 1 - t * x 0)] ?_ ?_).2
    · rw [hr, zero_sub, Valuation.map_neg] at this
      exact this
    · intro i; fin_cases i
      · exact hu
      · exact v_add_le v (v_mul_le v (hΩ t) hu) (hΩ _)
    · intro i; fin_cases i
      · simp
      · have e2 : m * u + (algebraMap Ω M (x 1) - m * algebraMap Ω M (x 0)) - (algebraMap Ω M t * u + algebraMap Ω M (x 1 - t * x 0)) =
            (m - algebraMap Ω M t) * (u - algebraMap Ω M (x 0)) := by
          simp only [map_sub, map_mul]; ring
        change v (m * u + (algebraMap Ω M (x 1) - m * algebraMap Ω M (x 0)) - (algebraMap Ω M t * u + algebraMap Ω M (x 1 - t * x 0))) < 1
        rw [e2]
        exact v_mul_lt v hm (v_sub_le v hu (hΩ _))
  -- factor
  by_contra hc
  push Not at hc
  have hspl := IsAlgClosed.splits f
  have hfac := hspl.eq_prod_roots
  have hev : (f.map (algebraMap Ω M)).eval u = algebraMap Ω M f.leadingCoeff * (f.roots.map fun s => u - algebraMap Ω M s).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod,
      Multiset.map_map, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun s _ => ?_
    simp
  rw [hev, map_mul, v_unit v hΩ (Polynomial.leadingCoeff_ne_zero.2 hne), one_mul] at hfu
  have hone : v (f.roots.map fun s => u - algebraMap Ω M s).prod = 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun y hy => ?_
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hy
    have hs0 : f.eval s = 0 := (Polynomial.mem_roots'.1 hs).2
    refine le_antisymm (v_sub_le v hu (hΩ s)) (not_lt.1 fun h => hc s h hs0)
  rw [hone] at hfu
  exact lt_irrefl _ hfu
end Edge

/-- restriction of `F` to the parametrized line `x + τ (q - x)` -/
noncomputable def parP {L : Type*} [Field L] [Algebra k L] (F : MvPolynomial (Fin 2) k) (x q : Fin 2 → L) : Polynomial L :=
  aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (q i - x i)) F

omit [Infinite k] in
lemma parP_eval {L : Type*} [Field L] [Algebra k L] (F : MvPolynomial (Fin 2) k) (x q : Fin 2 → L) (τ : L) :
    (parP F x q).eval τ = aeval (pt x q τ) F := by
  unfold parP
  induction F using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p r hp hr => simp only [map_add, Polynomial.eval_add, hp, hr]
  | mul_X p i hp => simp only [map_mul, aeval_X, Polynomial.eval_mul, hp]; simp [pt]

omit [Infinite k] in
lemma parP_deriv {L : Type*} [Field L] [Algebra k L] (F : MvPolynomial (Fin 2) k) (x q : Fin 2 → L) (τ : L) :
    (Polynomial.derivative (parP F x q)).eval τ = grd F (pt x q τ) (fun i => q i - x i) := by
  have ev := fun G : MvPolynomial (Fin 2) k => parP_eval G x q τ
  unfold parP grd at *
  induction F using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p r hp hr => simp only [map_add, Polynomial.derivative_add, Polynomial.eval_add, hp, hr]; ring
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, hp, ev, Derivation.leibniz,
      smul_eq_mul, map_add, pderiv_X]
    fin_cases i
    · simp [pt]; ring
    · simp [pt]; ring

omit [Infinite k] in
lemma pt_zero {L : Type*} [Field L] (x q : Fin 2 → L) : pt x q 0 = x := by ext i; simp [pt]
omit [Infinite k] in
lemma pt_one {L : Type*} [Field L] (x q : Fin 2 → L) : pt x q 1 = q := by ext i; simp [pt]

section Edge2
variable {Ω M Γ : Type*} [Field Ω] [Field M] [LinearOrderedCommGroupWithZero Γ] (v : Valuation M Γ)
  [Algebra k Ω] [Algebra k M] [Algebra Ω M] [IsScalarTower k Ω M]

/-- a point over `M` from one over `Ω` -/
def up (M : Type*) [Field M] [Algebra Ω M] (x : Fin 2 → Ω) : Fin 2 → M := fun i => algebraMap Ω M (x i)

omit [Infinite k] in
lemma aeval_up (x : Fin 2 → Ω) (F : MvPolynomial (Fin 2) k) : aeval (up M x) F = algebraMap Ω M (aeval x F) := by
  have : (IsScalarTower.toAlgHom k Ω M).comp (aeval x) = aeval (up M x) := MvPolynomial.algHom_ext fun i => by simp [up]
  rw [← this]; rfl

/-- the moving line through `x` -/
noncomputable def mvl (F : MvPolynomial (Fin 2) k) (x : Fin 2 → Ω) (m : M) : Polynomial M :=
  lineP F m (algebraMap Ω M (x 1) - m * algebraMap Ω M (x 0))

/-- the point with abscissa `u` on the moving line -/
def mp (x : Fin 2 → Ω) (m u : M) : Fin 2 → M := ![u, m * u + (algebraMap Ω M (x 1) - m * algebraMap Ω M (x 0))]

omit [Infinite k] in
lemma mvl_eval (F : MvPolynomial (Fin 2) k) (x : Fin 2 → Ω) (m u : M) : (mvl F x m).eval u = aeval (mp x m u) F := lineP_eval _ _ _ _

omit [Infinite k] [Algebra k Ω] [IsScalarTower k Ω M] [Algebra k M] in
lemma mp_cong (hΩ : ∀ ω : Ω, v (algebraMap Ω M ω) ≤ 1) (x : Fin 2 → Ω) (t s : Ω) (m u : M)
    (hm : v (m - algebraMap Ω M t) < 1) (hu : v (u - algebraMap Ω M s) < 1) :
    ∀ i, v (mp x m u i - up M ![s, t * s + (x 1 - t * x 0)] i) < 1 := by
  intro i; fin_cases i
  · exact hu
  · have e : m * u + (algebraMap Ω M (x 1) - m * algebraMap Ω M (x 0)) - algebraMap Ω M (t * s + (x 1 - t * x 0)) =
        (m - algebraMap Ω M t) * (u - algebraMap Ω M (x 0)) + (u - algebraMap Ω M s) * algebraMap Ω M t := by
      simp only [map_sub, map_mul, map_add]; ring
    change v (m * u + (algebraMap Ω M (x 1) - m * algebraMap Ω M (x 0)) - algebraMap Ω M (t * s + (x 1 - t * x 0))) < 1
    rw [e]
    have hu1 : v u ≤ 1 := v_le_of_cong v hu (hΩ s)
    exact v_add_lt v (v_mul_lt v hm (v_sub_le v hu1 (hΩ _))) (v_mul_lt v hu (hΩ _))

omit [Infinite k] in
lemma der_cong (hΩ : ∀ ω : Ω, v (algebraMap Ω M ω) ≤ 1) (F : MvPolynomial (Fin 2) k) (x : Fin 2 → Ω) (t s : Ω) (m u : M)
    (hm : v (m - algebraMap Ω M t) < 1) (hu : v (u - algebraMap Ω M s) < 1) :
    v ((Polynomial.derivative (mvl F x m)).eval u - algebraMap Ω M ((Polynomial.derivative (lineP F t (x 1 - t * x 0))).eval s)) < 1 := by
  have hk : ∀ c : k, v (algebraMap k M c) ≤ 1 := fun c => by rw [IsScalarTower.algebraMap_apply k Ω M]; exact hΩ _
  have hc := mp_cong v hΩ x t s m u hm hu
  have h0 := v_aeval v hk (pderiv 0 F) (mp x m u) (up M ![s, t * s + (x 1 - t * x 0)]) (fun i => hΩ _) hc
  have h1 := v_aeval v hk (pderiv 1 F) (mp x m u) (up M ![s, t * s + (x 1 - t * x 0)]) (fun i => hΩ _) hc
  rw [aeval_up] at h0 h1
  have e1 : (Polynomial.derivative (mvl F x m)).eval u = aeval (mp x m u) (pderiv 0 F) + m * aeval (mp x m u) (pderiv 1 F) := lineP_deriv _ _ _ _
  rw [e1, lineP_deriv, map_add, map_mul]
  set P0 := aeval (mp x m u) (pderiv 0 F)
  set P1 := aeval (mp x m u) (pderiv 1 F)
  set R0 := algebraMap Ω M (aeval ![s, t * s + (x 1 - t * x 0)] (pderiv 0 F))
  set R1 := algebraMap Ω M (aeval ![s, t * s + (x 1 - t * x 0)] (pderiv 1 F))
  have hm1 : v m ≤ 1 := v_le_of_cong v hm (hΩ t)
  have : P0 + m * P1 - (R0 + algebraMap Ω M t * R1) = (P0 - R0) + ((P1 - R1) * m + (m - algebraMap Ω M t) * R1) := by ring
  rw [this]
  exact v_add_lt v h0.2 (v_add_lt v (v_mul_lt v h1.2 hm1) (v_mul_lt v hm h1.1))

/-- **Edge bound.** -/
theorem edge (hΩ : ∀ ω : Ω, v (algebraMap Ω M ω) ≤ 1) (F : MvPolynomial (Fin 2) k) (x x' : Fin 2 → Ω) (t : Ω) (m : M)
    (hm : v (m - algebraMap Ω M t) < 1)
    (htan : (Polynomial.derivative (lineP F t (x 1 - t * x 0))).eval (x 0) = 0)
    (u c σ : M) (s s' : Ω) (hu : v (u - algebraMap Ω M s) < 1) (hc : v (c - algebraMap Ω M s') < 1) (hs' : s' ≠ x 0)
    (hsimple : (Polynomial.derivative (lineP F t (x 1 - t * x 0))).eval s ≠ 0)
    (A B : Ω) (hB : B ≠ 0) (hσ1 : σ ≠ 1)
    (hq : aeval (mp x m u) F = 0) (hw : (parP F (up M x') (mp x m u)).eval σ = 0)
    (hid : algebraMap Ω M A * (Polynomial.derivative (mvl F x m)).eval (algebraMap Ω M (x 0)) *
        ((Polynomial.derivative (parP F (up M x') (mp x m u))).eval 1 * σ) * (u - c) =
      algebraMap Ω M B * (Polynomial.derivative (parP F (up M x') (mp x m u))).eval 0 *
        (Polynomial.derivative (mvl F x m)).eval u * (1 - σ) * (algebraMap Ω M (x 0) - c)) :
    grd F x' (fun i => ![s, t * s + (x 1 - t * x 0)] i - x' i) = 0 := by
  have hk : ∀ c : k, v (algebraMap k M c) ≤ 1 := fun c => by rw [IsScalarTower.algebraMap_apply k Ω M]; exact hΩ _
  have hcong := mp_cong v hΩ x t s m u hm hu
  have hmp : ∀ i, v (mp x m u i) ≤ 1 := fun i => v_le_of_cong v (hcong i) (hΩ _)
  have hu1 : v u ≤ 1 := v_le_of_cong v hu (hΩ s)
  have hc1 : v c ≤ 1 := v_le_of_cong v hc (hΩ s')
  -- sizes
  have z1 : v ((Polynomial.derivative (mvl F x m)).eval (algebraMap Ω M (x 0))) < 1 := by
    have := der_cong v hΩ F x t (x 0) m (algebraMap Ω M (x 0)) hm (by simp)
    rw [htan, map_zero, sub_zero] at this
    exact this
  have z2 : v ((Polynomial.derivative (mvl F x m)).eval u) = 1 :=
    v_one_of_cong v (der_cong v hΩ F x t s m u hm hu) (v_unit v hΩ hsimple)
  have z3 : v (algebraMap Ω M (x 0) - c) = 1 := by
    have h1 : v (c - algebraMap Ω M (x 0)) = 1 := by
      refine v_one_of_cong v (y := algebraMap Ω M (s' - x 0)) ?_ (v_unit v hΩ (sub_ne_zero.2 hs'))
      have : c - algebraMap Ω M (x 0) - algebraMap Ω M (s' - x 0) = c - algebraMap Ω M s' := by rw [map_sub]; ring
      rw [this]; exact hc
    rw [v.map_sub_swap]; exact h1
  have hp : Int' v (parP F (up M x') (mp x m u)) := by
    refine int_aeval v hk _ (fun i => ?_) F
    exact int_add v (int_C v (hΩ _)) (int_mul v (int_X v) (int_C v (v_sub_le v (hmp i) (hΩ _))))
  have hp1 : (parP F (up M x') (mp x m u)).eval 1 = 0 := by rw [parP_eval, pt_one]; exact hq
  have th := theta v hp hp1 hw hσ1
  have hσ0 : v (1 - σ) ≠ 0 := (v.ne_zero_iff).2 (sub_ne_zero.2 hσ1.symm)
  have hval := congrArg v hid
  simp only [map_mul, v_unit v hΩ hB, z2, z3, one_mul, mul_one] at hval
  have g0 : v ((Polynomial.derivative (parP F (up M x') (mp x m u))).eval 0) < 1 := by
    by_contra hge
    push Not at hge
    have l1 : v (1 - σ) ≤ v ((Polynomial.derivative (parP F (up M x') (mp x m u))).eval 0) * v (1 - σ) := le_mul_of_one_le_left' hge
    rw [← hval] at l1
    have l2 : v (algebraMap Ω M A) * v ((Polynomial.derivative (mvl F x m)).eval (algebraMap Ω M (x 0))) *
        (v ((Polynomial.derivative (parP F (up M x') (mp x m u))).eval 1) * v σ) * v (u - c) < v (1 - σ) := by
      rw [map_mul] at th
      have a1 : v (algebraMap Ω M A) * v ((Polynomial.derivative (mvl F x m)).eval (algebraMap Ω M (x 0))) < 1 :=
        by rw [mul_comm]; exact mul_lt_one_of_lt_of_le z1 (hΩ A)
      have a2 : v (u - c) ≤ 1 := v_sub_le v hu1 hc1
      calc _ ≤ v (algebraMap Ω M A) * v ((Polynomial.derivative (mvl F x m)).eval (algebraMap Ω M (x 0))) * v (1 - σ) * 1 :=
            mul_le_mul' (mul_le_mul' le_rfl th) a2
        _ = v (algebraMap Ω M A) * v ((Polynomial.derivative (mvl F x m)).eval (algebraMap Ω M (x 0))) * v (1 - σ) := mul_one _
        _ < 1 * v (1 - σ) := by
            exact mul_lt_mul_of_pos_right a1 (zero_lt_iff.2 hσ0)
        _ = v (1 - σ) := one_mul _
    exact absurd l1 (not_le.2 l2)
  rw [parP_deriv, pt_zero] at g0
  by_contra hne
  have h1 : v (algebraMap Ω M (grd F x' (fun i => ![s, t * s + (x 1 - t * x 0)] i - x' i))) = 1 := v_unit v hΩ hne
  have h2 : v (grd F (up M x') (fun i => mp x m u i - up M x' i) - algebraMap Ω M (grd F x' (fun i => ![s, t * s + (x 1 - t * x 0)] i - x' i))) < 1 := by
    simp only [grd, aeval_up, map_add, map_mul, map_sub]
    have e : algebraMap Ω M (aeval x' (pderiv 0 F)) * (mp x m u 0 - up M x' 0) + algebraMap Ω M (aeval x' (pderiv 1 F)) * (mp x m u 1 - up M x' 1) -
        (algebraMap Ω M (aeval x' (pderiv 0 F)) * (algebraMap Ω M (![s, t * s + (x 1 - t * x 0)] 0) - algebraMap Ω M (x' 0)) +
          algebraMap Ω M (aeval x' (pderiv 1 F)) * (algebraMap Ω M (![s, t * s + (x 1 - t * x 0)] 1) - algebraMap Ω M (x' 1))) =
        (mp x m u 0 - up M ![s, t * s + (x 1 - t * x 0)] 0) * algebraMap Ω M (aeval x' (pderiv 0 F)) +
        (mp x m u 1 - up M ![s, t * s + (x 1 - t * x 0)] 1) * algebraMap Ω M (aeval x' (pderiv 1 F)) := by
      simp only [up]; ring
    rw [e]
    exact v_add_lt v (v_mul_lt v (hcong 0) (hΩ _)) (v_mul_lt v (hcong 1) (hΩ _))
  have h3 : v (grd F (up M x') (fun i => mp x m u i - up M x' i)) = 1 := v_one_of_cong v h2 h1
  rw [h3] at g0
  exact lt_irrefl _ g0
end Edge2

section Edge3
variable {Ω M Γ : Type*} [Field Ω] [Field M] [LinearOrderedCommGroupWithZero Γ] (v : Valuation M Γ)
  [Algebra k Ω] [Algebra k M] [Algebra Ω M] [IsScalarTower k Ω M]

omit [Infinite k] [Algebra k M] in
lemma int_cong {p : Polynomial M} (hp : Int' v p) {u w : M} (hw : v w ≤ 1) (hu : v u ≤ 1) (h : v (u - w) < 1) : v (p.eval u - p.eval w) < 1 := by
  obtain ⟨g, hg, hpg⟩ := int_div v (p := p - Polynomial.C (p.eval w))
    (by
      intro i
      rw [Polynomial.coeff_sub]
      exact v_sub_le v (hp i) (int_C v (int_eval v hp hw) i)) hw (by simp)
  have : p.eval u - p.eval w = (u - w) * g.eval u := by
    have := congrArg (Polynomial.eval u) hpg
    simpa using this
  rw [this]
  exact v_mul_lt v h (int_eval v hg hu)

omit [Infinite k] in
lemma mvl_int (hΩ : ∀ ω : Ω, v (algebraMap Ω M ω) ≤ 1) (F : MvPolynomial (Fin 2) k) (x : Fin 2 → Ω) (m : M) (hm : v m ≤ 1) : Int' v (mvl F x m) := by
  have hk : ∀ c : k, v (algebraMap k M c) ≤ 1 := fun c => by rw [IsScalarTower.algebraMap_apply k Ω M]; exact hΩ _
  refine int_aeval v hk _ (fun i => ?_) F
  fin_cases i
  · exact int_X v
  · exact int_add v (int_mul v (int_C v hm) (int_X v)) (int_C v (v_sub_le v (hΩ _) (v_mul_le v hm (hΩ _))))

omit [Infinite k] in
lemma mvl_deriv (F : MvPolynomial (Fin 2) k) (x : Fin 2 → Ω) (m : M) [Infinite M] :
    Polynomial.derivative (mvl F x m) = mvl (pderiv 0 F) x m + Polynomial.C m * mvl (pderiv 1 F) x m := by
  refine Polynomial.funext fun s => ?_
  rw [mvl, lineP_deriv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, mvl_eval, mvl_eval]
  rfl

/-- **Separability of the moving line section.** -/
theorem sep [IsAlgClosed Ω] [CharZero k] (hΩ : ∀ ω : Ω, v (algebraMap Ω M ω) ≤ 1) (F : MvPolynomial (Fin 2) k) (hd : 2 ≤ F.totalDegree)
    (x : Fin 2 → Ω) (t : Ω) (m : M) (hm : v (m - algebraMap Ω M t) < 1) (hmt : m ≠ algebraMap Ω M t)
    (hne : lineP F t (x 1 - t * x 0) ≠ 0) (hx : aeval x F = 0) (hFv : aeval x (pderiv 1 F) ≠ 0)
    (htan : aeval x (pderiv 0 F) + t * aeval x (pderiv 1 F) = 0)
    (T1 : ∀ u : Ω, (lineP F t (x 1 - t * x 0)).eval u = 0 → (Polynomial.derivative (lineP F t (x 1 - t * x 0))).eval u = 0 → u = x 0)
    (T2 : (Polynomial.derivative (Polynomial.derivative (lineP F t (x 1 - t * x 0)))).eval (x 0) ≠ 0)
    (htop : Polynomial.aeval t (topF F) ≠ 0) :
    ∃ H : Polynomial M, mvl F x m = (Polynomial.X - Polynomial.C (algebraMap Ω M (x 0))) * H ∧ H.natDegree = F.totalDegree - 1 ∧
      H ≠ 0 ∧ H.eval (algebraMap Ω M (x 0)) ≠ 0 ∧
      (∀ u, H.eval u = 0 → (∃ s : Ω, v (u - algebraMap Ω M s) < 1 ∧ (lineP F t (x 1 - t * x 0)).eval s = 0) ∧ (Polynomial.derivative H).eval u ≠ 0) ∧
      (∀ u w (s : Ω), H.eval u = 0 → H.eval w = 0 → v (u - algebraMap Ω M s) < 1 → v (w - algebraMap Ω M s) < 1 → u = w) := by
  have hinfM : Infinite M := by
    have cz : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
    infer_instance
  set a := algebraMap Ω M (x 0)
  have hm1 : v m ≤ 1 := v_le_of_cong v hm (hΩ t)
  have hint := mvl_int v hΩ F x m hm1
  have hxa : mp x m a = up M x := by
    ext i; fin_cases i
    · rfl
    · simp [mp, up, a]
  have ha0 : (mvl F x m).eval a = 0 := by rw [mvl_eval, hxa, aeval_up, hx, map_zero]
  obtain ⟨H, hHi, hH⟩ := int_div v hint (hΩ (x 0)) ha0
  have hpd : (mvl F x m).coeff F.totalDegree = Polynomial.aeval m (topF F) := lineP_top _ _ _
  -- top coefficient is a unit
  have htopv : v (Polynomial.aeval m (topF F)) = 1 := by
    refine v_one_of_cong v (y := algebraMap Ω M (Polynomial.aeval t (topF F))) ?_ (v_unit v hΩ htop)
    have hk : ∀ c : k, v (algebraMap k M c) ≤ 1 := fun c => by rw [IsScalarTower.algebraMap_apply k Ω M]; exact hΩ _
    have hti : Int' v ((topF F).map (algebraMap k M)) := fun i => by rw [Polynomial.coeff_map]; exact hk _
    have := int_cong v hti (hΩ t) hm1 hm
    rw [Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply] at this
    exact this
  have htop0 : (mvl F x m).coeff F.totalDegree ≠ 0 := by
    rw [hpd]; exact (v.ne_zero_iff).1 (by rw [htopv]; exact one_ne_zero)
  have hdeg : (mvl F x m).natDegree = F.totalDegree := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (lineP_natDegree _ _ _) htop0
  have hf0 : mvl F x m ≠ 0 := fun h => htop0 (by rw [h, Polynomial.coeff_zero])
  have hH0 : H ≠ 0 := fun h => hf0 (by rw [hH, h, mul_zero])
  have hHd : H.natDegree = F.totalDegree - 1 := by
    have := congrArg Polynomial.natDegree hH
    rw [hdeg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hH0, Polynomial.natDegree_X_sub_C] at this
    omega
  have hder : ∀ u, (Polynomial.derivative (mvl F x m)).eval u = H.eval u + (u - a) * (Polynomial.derivative H).eval u := by
    intro u
    rw [hH]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rfl
  have hHa : H.eval a ≠ 0 := by
    intro h
    have e := hder a
    rw [h, sub_self, zero_mul, add_zero, mvl_deriv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, mvl_eval, mvl_eval, hxa, aeval_up, aeval_up] at e
    have e2 := congrArg (algebraMap Ω M) htan
    rw [map_add, map_mul, map_zero] at e2
    have : (m - algebraMap Ω M t) * algebraMap Ω M (aeval x (pderiv 1 F)) = 0 := by linear_combination e - e2
    rcases mul_eq_zero.1 this with h' | h'
    · exact hmt (sub_eq_zero.1 h')
    · exact hFv ((map_eq_zero _).1 h')
  have hHi' := int_deriv v hHi
  -- values of the derivative at `a`
  have v2 : v (2 : M) = 1 := by
    have czΩ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
    have : (2 : M) = algebraMap Ω M 2 := (map_ofNat _ 2).symm
    rw [this]; exact v_unit v hΩ two_ne_zero
  have hH'a : v ((Polynomial.derivative H).eval a) = 1 := by
    have e1 : (Polynomial.derivative (Polynomial.derivative (mvl F x m))).eval a = 2 * (Polynomial.derivative H).eval a := by
      rw [hH]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
        Polynomial.derivative_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
      ring
    have hinfΩ : Infinite Ω := by
      have czΩ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
      infer_instance
    have e2 : Polynomial.derivative (lineP F t (x 1 - t * x 0)) = lineP (pderiv 0 F) t (x 1 - t * x 0) + Polynomial.C t * lineP (pderiv 1 F) t (x 1 - t * x 0) := by
      refine Polynomial.funext fun s => ?_
      rw [lineP_deriv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, lineP_eval, lineP_eval]
    have c0 := der_cong v hΩ (pderiv 0 F) x t (x 0) m a hm (by simp [a])
    have c1 := der_cong v hΩ (pderiv 1 F) x t (x 0) m a hm (by simp [a])
    have hc1i : v ((Polynomial.derivative (mvl (pderiv 1 F) x m)).eval a) ≤ 1 :=
      int_eval v (int_deriv v (mvl_int v hΩ _ x m hm1)) (hΩ _)
    have cong : v ((Polynomial.derivative (Polynomial.derivative (mvl F x m))).eval a -
        algebraMap Ω M ((Polynomial.derivative (Polynomial.derivative (lineP F t (x 1 - t * x 0)))).eval (x 0))) < 1 := by
      rw [mvl_deriv, e2, Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
        Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, map_add, map_mul]
      set P0 := (Polynomial.derivative (mvl (pderiv 0 F) x m)).eval a
      set P1 := (Polynomial.derivative (mvl (pderiv 1 F) x m)).eval a
      set R0 := algebraMap Ω M ((Polynomial.derivative (lineP (pderiv 0 F) t (x 1 - t * x 0))).eval (x 0))
      set R1 := algebraMap Ω M ((Polynomial.derivative (lineP (pderiv 1 F) t (x 1 - t * x 0))).eval (x 0))
      have : P0 + m * P1 - (R0 + algebraMap Ω M t * R1) = (P0 - R0) + ((m - algebraMap Ω M t) * P1 + (P1 - R1) * algebraMap Ω M t) := by ring
      rw [this]
      exact v_add_lt v c0 (v_add_lt v (v_mul_lt v hm hc1i) (v_mul_lt v c1 (hΩ t)))
    have := v_one_of_cong v cong (v_unit v hΩ T2)
    rw [e1, map_mul, v2, one_mul] at this
    exact this
  -- roots
  have hroot : ∀ u, H.eval u = 0 → v u ≤ 1 ∧ (∃ s : Ω, v (u - algebraMap Ω M s) < 1 ∧ (lineP F t (x 1 - t * x 0)).eval s = 0) ∧
      v ((Polynomial.derivative H).eval u) = 1 := by
    intro u hu
    have hfu : (mvl F x m).eval u = 0 := by rw [hH, Polynomial.eval_mul, hu, mul_zero]
    have hvu : v u ≤ 1 := root_int v hint F.totalDegree (lineP_natDegree _ _ _) (by omega) (by rw [hpd]; exact htopv) hfu
    obtain ⟨s, hs, hs0⟩ := spec_root v hΩ F x t m hm hne u hvu hfu
    refine ⟨hvu, ⟨s, hs, hs0⟩, ?_⟩
    by_cases hsx : s = x 0
    · rw [hsx] at hs
      exact v_one_of_cong v (int_cong v hHi' (hΩ (x 0)) hvu hs) hH'a
    · have hs1 : (Polynomial.derivative (lineP F t (x 1 - t * x 0))).eval s ≠ 0 := fun h => hsx (T1 s hs0 h)
      have h1 := v_one_of_cong v (der_cong v hΩ F x t s m u hm hs) (v_unit v hΩ hs1)
      rw [hder, hu, zero_add, map_mul] at h1
      have hle := int_eval v hHi' hvu
      have hle2 : v (u - a) ≤ 1 := v_sub_le v hvu (hΩ _)
      refine le_antisymm hle (not_lt.1 fun hlt => ?_)
      have := mul_lt_one_of_lt_of_le hlt hle2
      rw [mul_comm, h1] at this
      exact lt_irrefl _ this
  refine ⟨H, hH, hHd, hH0, hHa, fun u hu => ⟨(hroot u hu).2.1, ?_⟩, fun u w s hu hw h1 h2 => ?_⟩
  · exact (v.ne_zero_iff).1 (by rw [(hroot u hu).2.2]; exact one_ne_zero)
  · by_contra hne'
    obtain ⟨g, hg, hHg⟩ := int_div v hHi (hroot u hu).1 hu
    have hgw : g.eval w = 0 := by
      have := hw
      rw [hHg] at this
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hne'))
    have hder' : (Polynomial.derivative H).eval u = g.eval u := by rw [hHg]; simp [Polynomial.derivative_mul]
    have huw : v (u - w) < 1 := by
      have : u - w = (u - algebraMap Ω M s) - (w - algebraMap Ω M s) := by ring
      rw [this]; exact v_sub_lt v h1 h2
    have := int_cong v hg (hroot w hw).1 (hroot u hu).1 huw
    rw [hgw, sub_zero, ← hder', (hroot u hu).2.2] at this
    exact lt_irrefl _ this
end Edge3

omit [Infinite k] in
/-- the limit tangent meets the other tangent at one abscissa only -/
lemma unique_rho {Ω : Type*} [Field Ω] [Algebra k Ω] (F : MvPolynomial (Fin 2) k) (x x' : Fin 2 → Ω) (t : Ω)
    (hx' : aeval x' F = 0) (hFv' : aeval x' (pderiv 1 F) ≠ 0) (hne : x ≠ x')
    (T1 : ∀ u : Ω, (lineP F t (x 1 - t * x 0)).eval u = 0 → (Polynomial.derivative (lineP F t (x 1 - t * x 0))).eval u = 0 → u = x 0)
    (s1 s2 : Ω) (h1 : grd F x' (fun i => ![s1, t * s1 + (x 1 - t * x 0)] i - x' i) = 0)
    (h2 : grd F x' (fun i => ![s2, t * s2 + (x 1 - t * x 0)] i - x' i) = 0) : s1 = s2 := by
  by_contra hs
  simp only [grd, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  have e1 : aeval x' (pderiv 0 F) + t * aeval x' (pderiv 1 F) = 0 := by
    have : (s1 - s2) * (aeval x' (pderiv 0 F) + t * aeval x' (pderiv 1 F)) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hs)
  have e2 : x' 1 = t * x' 0 + (x 1 - t * x 0) := by
    have : aeval x' (pderiv 1 F) * (t * x' 0 + (x 1 - t * x 0) - x' 1) = 0 := by linear_combination h1 - (s1 - x' 0) * e1
    exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hFv')).symm
  have hx'' : ![x' 0, t * x' 0 + (x 1 - t * x 0)] = x' := by
    ext i; fin_cases i
    · rfl
    · exact e2.symm
  have h0 := T1 (x' 0) (by rw [lineP_eval, hx'']; exact hx') (by rw [lineP_deriv, hx'']; exact e1)
  apply hne
  ext i; fin_cases i
  · exact h0.symm
  · change x 1 = x' 1
    rw [e2, h0]; ring

/-! ### Automorphisms -/
omit [Infinite k] in
lemma ext_hom {K S M : Type*} [Field K] [Field S] [Field M] [IsAlgClosed M] (φ1 : K →+* S) (φ2 : K →+* M)
    (halg : ∀ s : S, ∃ p : Polynomial K, p ≠ 0 ∧ Polynomial.eval₂ φ1 s p = 0) : ∃ ρ : S →+* M, ρ.comp φ1 = φ2 := by
  letI := φ1.toAlgebra
  letI := φ2.toAlgebra
  have : Algebra.IsAlgebraic K S := ⟨fun s => by
    obtain ⟨p, hp, h⟩ := halg s
    exact ⟨p, hp, h⟩⟩
  let ρ : S →ₐ[K] M := IsAlgClosed.lift
  exact ⟨ρ.toRingHom, RingHom.ext fun a => ρ.commutes a⟩

omit [Infinite k] in
lemma algc {Ω M : Type*} [Field Ω] [Field M] [Algebra Ω M] [IsAlgClosed Ω] {s : M} (h : IsAlgebraic Ω s) : ∃ ω, algebraMap Ω M ω = s := by
  have hi : IsIntegral Ω s := h.isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible hi)
  have := minpoly.mem_range_of_degree_eq_one Ω s hd
  exact this

section Aut
variable {Ω M : Type*} [Field Ω] [Field M] [Algebra k Ω] [Algebra k M] [Algebra Ω M] [IsScalarTower k Ω M]

/-- `F` with coefficients in `Ω` -/
noncomputable def FΩ (Ω : Type*) [Field Ω] [Algebra k Ω] (F : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 2) Ω := MvPolynomial.map (algebraMap k Ω) F

omit [Infinite k] in
lemma aeval_FΩ (F : MvPolynomial (Fin 2) k) (x : Fin 2 → M) : aeval x (FΩ Ω F) = aeval x F := by
  rw [FΩ, aeval_map_algebraMap]

/-- a point of the moving line is generic on the curve -/
lemma generic_pt [IsAlgClosed Ω] (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree)
    (hinf : {v : Fin 2 → k | eval v F = 0}.Infinite) (x : Fin 2 → Ω) (m u : M)
    (hm : ∀ ω : Ω, m ≠ algebraMap Ω M ω) (hu : aeval (mp x m u) F = 0) (hua : u ≠ algebraMap Ω M (x 0))
    (g : MvPolynomial (Fin 2) Ω) (hg : aeval (mp x m u) g = 0) : FΩ Ω F ∣ g := by
  have hinfΩ : Infinite Ω := Infinite.of_injective _ (algebraMap k Ω).injective
  have hirr : Irreducible (FΩ Ω F) := irr_ext F hF h2 hinf Ω
  by_contra hnd
  have h1 := bez_coord (FΩ Ω F) g hirr hnd (mp x m u) (by rw [aeval_FΩ]; exact hu) hg
  obtain ⟨ω1, hω1⟩ : ∃ ω, algebraMap Ω M ω = mp x m u 1 := algc h1
  have hhor := horiz_ne (L := Ω) F hF h2 hinf ω1
  have h0 : IsAlgebraic Ω (mp x m u 0) := by
    refine ⟨aeval ![Polynomial.X, Polynomial.C ω1] F, hhor, ?_⟩
    have e : (Polynomial.aeval (mp x m u 0)).toRingHom.comp (aeval ![Polynomial.X, Polynomial.C ω1] : MvPolynomial (Fin 2) k →ₐ[k] Polynomial Ω).toRingHom =
        (aeval (mp x m u) : MvPolynomial (Fin 2) k →ₐ[k] M).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp [Polynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      · fin_cases i
        · simp
        · simp [hω1]
    have := congrArg (fun φ : MvPolynomial (Fin 2) k →+* M => φ F) e
    exact this.trans hu
  obtain ⟨ω0, hω0⟩ : ∃ ω, algebraMap Ω M ω = mp x m u 0 := algc h0
  have hu' : u = algebraMap Ω M ω0 := hω0.symm
  have hne : ω0 - x 0 ≠ 0 := fun h => hua (by rw [hu', sub_eq_zero.1 h])
  refine hm ((ω1 - x 1) / (ω0 - x 0)) ?_
  have e1 : algebraMap Ω M ω1 = m * u + (algebraMap Ω M (x 1) - m * algebraMap Ω M (x 0)) := hω1
  have hne' : algebraMap Ω M ω0 - algebraMap Ω M (x 0) ≠ 0 := by rw [← map_sub]; exact (map_ne_zero _).2 hne
  rw [map_div₀, map_sub, map_sub, eq_div_iff hne', e1, hu']; ring

/-- **Homogeneity.** Any two points of the moving section are exchanged by an `Ω`-embedding fixing `m`. -/
theorem homog [IsAlgClosed Ω] [IsAlgClosed M] (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree)
    (hinf : {v : Fin 2 → k | eval v F = 0}.Infinite) (x : Fin 2 → Ω) (m u w : M)
    (hm : ∀ ω : Ω, m ≠ algebraMap Ω M ω) (hu : aeval (mp x m u) F = 0) (hua : u ≠ algebraMap Ω M (x 0))
    (hw : aeval (mp x m w) F = 0) (hwa : w ≠ algebraMap Ω M (x 0))
    (halg : ∀ s : M, IsAlgebraic (IntermediateField.adjoin Ω {m}) s) :
    ∃ ρ : M →+* M, (∀ ω : Ω, ρ (algebraMap Ω M ω) = algebraMap Ω M ω) ∧ ρ m = m ∧ ρ u = w := by
  have hinfΩ : Infinite Ω := Infinite.of_injective _ (algebraMap k Ω).injective
  have hirr : Irreducible (FΩ Ω F) := irr_ext F hF h2 hinf Ω
  let I : Ideal (MvPolynomial (Fin 2) Ω) := Ideal.span {FΩ Ω F}
  have hprime : I.IsPrime := (Ideal.span_singleton_prime hirr.ne_zero).2 hirr.prime
  let A := MvPolynomial (Fin 2) Ω ⧸ I
  have mk : ∀ u : M, aeval (mp x m u) F = 0 → u ≠ algebraMap Ω M (x 0) →
      ∃ φ : FractionRing A →+* M, (∀ g : MvPolynomial (Fin 2) Ω, φ (algebraMap A _ (Ideal.Quotient.mk I g)) = aeval (mp x m u) g) := by
    intro u hu hua
    let θ : A →+* M := Ideal.Quotient.lift I (aeval (mp x m u) : MvPolynomial (Fin 2) Ω →ₐ[Ω] M).toRingHom (by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
      change aeval (mp x m u) (FΩ Ω F * b) = 0
      rw [map_mul, aeval_FΩ, hu, zero_mul])
    have hθ : Function.Injective θ := by
      rw [injective_iff_map_eq_zero]
      intro a
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
      intro hg
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.2 (generic_pt F hF h2 hinf x m u hm hu hua g hg)
    exact ⟨IsFractionRing.lift hθ, fun g => IsFractionRing.lift_algebraMap hθ _⟩
  obtain ⟨φ1, h1⟩ := mk u hu hua
  obtain ⟨φ2, hφ2⟩ := mk w hw hwa
  have cst1 : ∀ ω : Ω, φ1 (algebraMap A _ (Ideal.Quotient.mk I (C ω))) = algebraMap Ω M ω := fun ω => by rw [h1]; simp
  have cst2 : ∀ ω : Ω, φ2 (algebraMap A _ (Ideal.Quotient.mk I (C ω))) = algebraMap Ω M ω := fun ω => by rw [hφ2]; simp
  -- the slope
  let mm : FractionRing A := (algebraMap A _ (Ideal.Quotient.mk I (X 1 - C (x 1)))) / (algebraMap A _ (Ideal.Quotient.mk I (X 0 - C (x 0))))
  have slope : ∀ (u : M) (φ : FractionRing A →+* M), u ≠ algebraMap Ω M (x 0) →
      (∀ g : MvPolynomial (Fin 2) Ω, φ (algebraMap A _ (Ideal.Quotient.mk I g)) = aeval (mp x m u) g) → φ mm = m := by
    intro u φ hua hφ
    simp only [mm]
    rw [map_div₀, hφ, hφ]
    simp only [map_sub, aeval_X, aeval_C]
    have : u - algebraMap Ω M (x 0) ≠ 0 := sub_ne_zero.2 hua
    change (m * u + (algebraMap Ω M (x 1) - m * algebraMap Ω M (x 0)) - algebraMap Ω M (x 1)) / (u - algebraMap Ω M (x 0)) = m
    field_simp; ring
  have hmm1 := slope u φ1 hua h1
  have hmm2 := slope w φ2 hwa hφ2
  -- algebraicity over the image of `φ1`
  have hal : ∀ s : M, ∃ p : Polynomial (FractionRing A), p ≠ 0 ∧ Polynomial.eval₂ φ1 s p = 0 := by
    intro s
    letI := φ1.toAlgebra
    let R : Subfield M := φ1.fieldRange
    have hsub : ∀ z : IntermediateField.adjoin Ω {m}, ∃ a : FractionRing A, φ1 a = z := by
      intro z
      have hz : (z : M) ∈ (IntermediateField.adjoin Ω {m}) := z.2
      refine IntermediateField.adjoin_induction (p := fun y _ => ∃ a : FractionRing A, φ1 a = y) Ω ?_ ?_ ?_ ?_ ?_ hz
      · rintro y rfl
        exact ⟨mm, hmm1⟩
      · intro ω; exact ⟨_, cst1 ω⟩
      · rintro y z _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
      · rintro y _ ⟨a, rfl⟩; exact ⟨a⁻¹, map_inv₀ _ _⟩
      · rintro y z _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ _ _⟩
    obtain ⟨p, hp, hps⟩ := halg s
    choose ψ hψ using hsub
    have hψinj : ∀ z, ψ z = 0 → z = 0 := by
      intro z hz
      have := hψ z
      rw [hz, map_zero] at this
      exact Subtype.ext this.symm
    let ψh : IntermediateField.adjoin Ω {m} →+* FractionRing A :=
      { toFun := ψ
        map_one' := φ1.injective (by rw [hψ, map_one]; rfl)
        map_mul' := fun a b => φ1.injective (by rw [map_mul, hψ, hψ, hψ]; rfl)
        map_zero' := φ1.injective (by rw [hψ, map_zero]; rfl)
        map_add' := fun a b => φ1.injective (by rw [map_add, hψ, hψ, hψ]; rfl) }
    refine ⟨p.map ψh, (Polynomial.map_ne_zero_iff ψh.injective).2 hp, ?_⟩
    rw [Polynomial.eval₂_map]
    have : φ1.comp ψh = algebraMap _ M := RingHom.ext fun z => hψ z
    rw [this]; exact hps
  obtain ⟨ρ, hρ⟩ := ext_hom φ1 φ2 hal
  have hρ' : ∀ a, ρ (φ1 a) = φ2 a := fun a => congrArg (fun f : FractionRing A →+* M => f a) hρ
  refine ⟨ρ, fun ω => ?_, ?_, ?_⟩
  · have := hρ' (algebraMap A _ (Ideal.Quotient.mk I (C ω)))
    rw [cst1, cst2] at this
    exact this
  · conv_lhs => rw [← hmm1]
    rw [hρ', hmm2]
  · have e1 : φ1 (algebraMap A _ (Ideal.Quotient.mk I (X 0))) = u := by rw [h1]; simp [mp]
    rw [← e1, hρ', hφ2]; simp [mp]
end Aut

/-! ### The contradiction over an algebraically closed field with a derivation -/
section Final
variable {Ω : Type*} [Field Ω] [Algebra k Ω]

/-- the closed relation between `c`, `u`, `σ` on the moving line -/
def EdgeRel {M : Type*} [Field M] [Algebra k M] [Algebra Ω M] (F : MvPolynomial (Fin 2) k) (x x' : Fin 2 → Ω) (A B : Ω) (m c u σ : M) : Prop :=
  σ ≠ 1 ∧ (parP F (up M x') (mp x m u)).eval σ = 0 ∧
  algebraMap Ω M A * (Polynomial.derivative (mvl F x m)).eval (algebraMap Ω M (x 0)) *
        ((Polynomial.derivative (parP F (up M x') (mp x m u))).eval 1 * σ) * (u - c) =
      algebraMap Ω M B * (Polynomial.derivative (parP F (up M x') (mp x m u))).eval 0 *
        (Polynomial.derivative (mvl F x m)).eval u * (1 - σ) * (algebraMap Ω M (x 0) - c)

omit [Infinite k] in
/-- field embeddings preserve everything -/
lemma map_aeval_hom {M : Type*} [Field M] [Algebra k M] (ρ : M →+* M) (hk : ∀ c : k, ρ (algebraMap k M c) = algebraMap k M c)
    (F : MvPolynomial (Fin 2) k) (x : Fin 2 → M) : ρ (aeval x F) = aeval (fun i => ρ (x i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [hk]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, hp]

omit [Infinite k] in
lemma edge_map {M : Type*} [Field M] [Algebra k M] [Algebra Ω M] [IsScalarTower k Ω M] (ρ : M →+* M)
    (hρ : ∀ ω : Ω, ρ (algebraMap Ω M ω) = algebraMap Ω M ω)
    (F : MvPolynomial (Fin 2) k) (x x' : Fin 2 → Ω) (A B : Ω) (m c u σ : M) (hm : ρ m = m)
    (h : EdgeRel F x x' A B m c u σ) : EdgeRel F x x' A B m (ρ c) (ρ u) (ρ σ) := by
  have hk : ∀ c : k, ρ (algebraMap k M c) = algebraMap k M c := fun c => by rw [IsScalarTower.algebraMap_apply k Ω M, hρ]
  have hmp : ∀ u, (fun i => ρ (mp x m u i)) = mp x m (ρ u) := by
    intro u; ext i; fin_cases i
    · rfl
    · simp [mp, hm, hρ]
  have hup : (fun i => ρ (up M x' i)) = up M x' := by ext i; exact hρ _
  have d1 : ∀ u, ρ ((Polynomial.derivative (mvl F x m)).eval u) = (Polynomial.derivative (mvl F x m)).eval (ρ u) := by
    intro u
    have e : ∀ u, (Polynomial.derivative (mvl F x m)).eval u = aeval (mp x m u) (pderiv 0 F) + m * aeval (mp x m u) (pderiv 1 F) := fun u => lineP_deriv _ _ _ _
    rw [e, e, map_add, map_mul, hm, map_aeval_hom ρ hk, map_aeval_hom ρ hk, hmp]
  have hptc : ∀ u τ, (fun i => ρ (pt (up M x') (mp x m u) τ i)) = pt (up M x') (mp x m (ρ u)) (ρ τ) := by
    intro u τ; ext i
    have h1 : ρ (mp x m u i) = mp x m (ρ u) i := congrFun (hmp u) i
    have h2 : ρ (up M x' i) = up M x' i := congrFun hup i
    simp only [pt, map_add, map_mul, map_sub, h1, h2]
  have d2 : ∀ u τ, ρ ((Polynomial.derivative (parP F (up M x') (mp x m u))).eval τ) = (Polynomial.derivative (parP F (up M x') (mp x m (ρ u)))).eval (ρ τ) := by
    intro u τ
    rw [parP_deriv, parP_deriv]
    simp only [grd, map_add, map_mul, map_sub, map_aeval_hom ρ hk, hptc]
    have h1 : ∀ i, ρ (mp x m u i) = mp x m (ρ u) i := fun i => congrFun (hmp u) i
    have h2 : ∀ i, ρ (up M x' i) = up M x' i := fun i => congrFun hup i
    rw [h1, h1, h2, h2]
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun h => h1 (ρ.injective (by rw [h, map_one])), ?_, ?_⟩
  · have := congrArg ρ h2
    rw [parP_eval, map_aeval_hom ρ hk, hptc, map_zero] at this
    rw [parP_eval]; exact this
  · have := congrArg ρ h3
    simp only [map_mul, map_sub, map_one, hρ, d1, d2, map_zero] at this
    exact this

/-- **Degree at least five: no generic moving family.** -/
theorem contra5 [CharZero k] [IsAlgClosed Ω] {M Γ : Type*} [Field M] [IsAlgClosed M] [LinearOrderedCommGroupWithZero Γ]
    [Algebra k M] [Algebra Ω M] [IsScalarTower k Ω M] (v : Valuation M Γ) (hΩ : ∀ ω : Ω, v (algebraMap Ω M ω) ≤ 1)
    (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (hd : 5 ≤ F.totalDegree) (hinf : {v : Fin 2 → k | eval v F = 0}.Infinite)
    (δ : Derivation k Ω Ω) (x x' : Fin 2 → Ω) (hx : aeval x F = 0) (hx' : aeval x' F = 0) (hxx : x ≠ x') (hδ : δ (x 0) ≠ 0)
    (hFv : aeval x (pderiv 1 F) ≠ 0) (hFv' : aeval x' (pderiv 1 F) ≠ 0) (A B : Ω) (hB : B ≠ 0)
    (t : Ω) (ht : aeval x (pderiv 0 F) + t * aeval x (pderiv 1 F) = 0) (hdt : δ t ≠ 0)
    (T1 : ∀ u : Ω, (lineP F t (x 1 - t * x 0)).eval u = 0 → (Polynomial.derivative (lineP F t (x 1 - t * x 0))).eval u = 0 → u = x 0)
    (T2 : (Polynomial.derivative (Polynomial.derivative (lineP F t (x 1 - t * x 0)))).eval (x 0) ≠ 0)
    (m : M) (hm : v (m - algebraMap Ω M t) < 1) (hmΩ : ∀ ω : Ω, m ≠ algebraMap Ω M ω)
    (halg : ∀ s : M, IsAlgebraic (IntermediateField.adjoin Ω {m}) s)
    (c u σ : M) (hc : aeval (mp x m c) F = 0) (hca : c ≠ algebraMap Ω M (x 0)) (hu : aeval (mp x m u) F = 0) (hua : u ≠ algebraMap Ω M (x 0))
    (hrel : EdgeRel F x x' A B m c u σ) : False := by
  have hne := lineP_ne (L := Ω) F hF (by omega) hinf t (x 1 - t * x 0)
  have htop : Polynomial.aeval t (topF F) ≠ 0 := by
    intro h0
    refine hdt (const_root δ ((topF F).map (algebraMap k Ω)) ?_ (fun i => ?_) t ?_)
    · exact (Polynomial.map_ne_zero_iff (algebraMap k Ω).injective).2 (topF_ne F hF.ne_zero)
    · rw [Polynomial.coeff_map, Derivation.map_algebraMap]
    · rw [Polynomial.eval_map_algebraMap]; exact h0
  obtain ⟨H, hH, hHd, hH0, hHa, hroots, hsep⟩ := sep v hΩ F (by omega) x t m hm (hmΩ t) hne hx hFv ht T1 T2 htop
  set a := algebraMap Ω M (x 0)
  -- vertices
  have hR : ∀ u, H.eval u = 0 ↔ aeval (mp x m u) F = 0 ∧ u ≠ a := by
    intro u
    rw [← mvl_eval, hH]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero]
    constructor
    · intro h; exact ⟨Or.inr h, fun he => hHa (he ▸ h)⟩
    · rintro ⟨h | h, hne⟩
      · exact absurd (sub_eq_zero.1 h) hne
      · exact h
  let Rt := {u // u ∈ H.roots.toFinset}
  have hmem : ∀ u, u ∈ H.roots.toFinset ↔ H.eval u = 0 := by
    intro u; rw [Multiset.mem_toFinset, Polynomial.mem_roots hH0]; rfl
  have hcard : 4 ≤ Fintype.card Rt := by
    have hnd : H.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro b
      by_contra hcb
      push Not at hcb
      rw [Polynomial.count_roots] at hcb
      have hb0 : H.eval b = 0 := (Polynomial.rootMultiplicity_pos hH0).1 (by omega)
      have := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hH0).1 hcb
      exact (hroots b hb0).2 this.2
    have h1 : Fintype.card Rt = H.roots.toFinset.card := Fintype.card_coe _
    rw [h1, Multiset.toFinset_card_of_nodup hnd, (IsAlgClosed.splits H).natDegree_eq_card_roots.symm, hHd]
    omega
  let E : Rt → Rt → Prop := fun c d => ∃ σ, EdgeRel F x x' A B m (c : M) (d : M) σ
  -- specialization of vertices
  have hsp : ∀ r : Rt, ∃ s : Ω, v ((r : M) - algebraMap Ω M s) < 1 ∧ (lineP F t (x 1 - t * x 0)).eval s = 0 := fun r =>
    (hroots r ((hmem _).1 r.2)).1
  choose sp hsp1 hsp2 using hsp
  have spinj : ∀ r r' : Rt, sp r = sp r' → r = r' := by
    intro r r' h
    exact Subtype.ext (hsep r r' (sp r) ((hmem _).1 r.2) ((hmem _).1 r'.2) (hsp1 r) (by rw [h]; exact hsp1 r'))
  have htan0 : (Polynomial.derivative (lineP F t (x 1 - t * x 0))).eval (x 0) = 0 := by
    rw [lineP_deriv]
    have : ![x 0, t * x 0 + (x 1 - t * x 0)] = x := by
      ext i; fin_cases i
      · rfl
      · simp
    rw [this]; exact ht
  -- the exceptional vertices
  have r0 : Rt := ⟨u, (hmem u).2 ((hR u).2 ⟨hu, hua⟩)⟩
  obtain ⟨o, ho⟩ : ∃ o : Rt, ∀ r, sp r = x 0 → r = o := by
    by_cases h : ∃ r, sp r = x 0
    · obtain ⟨o, ho⟩ := h
      exact ⟨o, fun r hr => spinj r o (hr.trans ho.symm)⟩
    · exact ⟨r0, fun r hr => absurd ⟨r, hr⟩ h⟩
  have key : ∀ c d : Rt, E c d → c ≠ o → d ≠ o → grd F x' (fun i => ![sp d, t * sp d + (x 1 - t * x 0)] i - x' i) = 0 := by
    rintro c d ⟨σ, h1, h2, h3⟩ hco hdo
    have hc0 : sp c ≠ x 0 := fun h => hco (ho c h)
    have hd0 : sp d ≠ x 0 := fun h => hdo (ho d h)
    exact edge v hΩ F x x' t m hm htan0 d c σ (sp d) (sp c) (hsp1 d) (hsp1 c) hc0 (fun h => hd0 (T1 _ (hsp2 d) h)) A B hB h1
      (((hR d).1 ((hmem _).1 d.2)).1) h2 h3
  obtain ⟨e, he⟩ : ∃ e : Rt, ∀ c d, E c d → c ≠ o → d ≠ o → d = e := by
    by_cases h : ∃ c d, E c d ∧ c ≠ o ∧ d ≠ o
    · obtain ⟨c0, d0, h1, h2, h3⟩ := h
      refine ⟨d0, fun c d hE hc hd => spinj d d0 ?_⟩
      exact unique_rho F x x' t hx' hFv' hxx T1 _ _ (key c d hE hc hd) (key c0 d0 h1 h2 h3)
    · exact ⟨r0, fun c d hE hc hd => absurd ⟨c, d, hE, hc, hd⟩ h⟩
  refine digraph E hcard (fun a' b' => ?_) ⟨⟨c, (hmem c).2 ((hR c).2 ⟨hc, hca⟩)⟩, ⟨u, (hmem u).2 ((hR u).2 ⟨hu, hua⟩)⟩, σ, hrel⟩ o e he
  -- transitivity
  obtain ⟨ha1, ha2⟩ := (hR a').1 ((hmem _).1 a'.2)
  obtain ⟨hb1, hb2⟩ := (hR b').1 ((hmem _).1 b'.2)
  obtain ⟨ρ, hρΩ, hρm, hρab⟩ := homog F hF (by omega) hinf x m a' b' hmΩ ha1 ha2 hb1 hb2 halg
  have hk : ∀ c : k, ρ (algebraMap k M c) = algebraMap k M c := fun c => by rw [IsScalarTower.algebraMap_apply k Ω M, hρΩ]
  have hρR : ∀ r : Rt, ρ r ∈ H.roots.toFinset := by
    intro r
    obtain ⟨h1, h2⟩ := (hR r).1 ((hmem _).1 r.2)
    refine (hmem _).2 ((hR _).2 ⟨?_, fun h => h2 (ρ.injective (h.trans (hρΩ _).symm))⟩)
    have := congrArg ρ h1
    rw [map_aeval_hom ρ hk, map_zero] at this
    have hmp : (fun i => ρ (mp x m (r : M) i)) = mp x m (ρ r) := by
      ext i; fin_cases i
      · rfl
      · simp [mp, hρm, hρΩ]
    rw [hmp] at this; exact this
  let f : Rt → Rt := fun r => ⟨ρ r, hρR r⟩
  have hf : Function.Injective f := fun r r' h => Subtype.ext (ρ.injective (congrArg Subtype.val h))
  let π : Rt ≃ Rt := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  have hfwd : ∀ c d, E c d → E (π c) (π d) := by
    rintro c d ⟨σ, h⟩
    exact ⟨ρ σ, edge_map ρ hρΩ F x x' A B m c d σ hρm h⟩
  refine ⟨π, Subtype.ext hρab, fun c d => ⟨hfwd c d, fun h => ?_⟩⟩
  -- finiteness gives the converse
  let S : Finset (Rt × Rt) := univ.filter fun p => E p.1 p.2
  have hS : S.image (fun p => (π p.1, π p.2)) = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_filter.2 ⟨mem_univ _, hfwd _ _ (Finset.mem_filter.1 hq).2⟩
    · rw [Finset.card_image_of_injective]
      intro p q hpq
      obtain ⟨h1, h2⟩ := Prod.mk.inj hpq
      exact Prod.ext (π.injective h1) (π.injective h2)
  have hmemS : (π c, π d) ∈ S.image (fun p => (π p.1, π p.2)) := by rw [hS]; exact Finset.mem_filter.2 ⟨mem_univ _, h⟩
  obtain ⟨q, hq, hq'⟩ := Finset.mem_image.1 hmemS
  obtain ⟨h1, h2⟩ := Prod.mk.inj hq'
  have := (Finset.mem_filter.1 hq).2
  rw [π.injective h1, π.injective h2] at this
  exact this
end Final
end Uq
#print axioms Uq.contra5
#print axioms Uq.rare_main
#print axioms Uq.exists_deriv
#print axioms Uq.tangent
