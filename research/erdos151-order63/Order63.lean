import FormalConjectures.ErdosProblems.«151»
import Mathlib

/-! Prescribed-star colouring of K4-free graphs with at most 14 edges.
A colouring is a "red" graph `K`; every other edge of `B` is blue. -/

open Finset SimpleGraph
open scoped Classical
set_option linter.unusedSectionVars false

namespace Erdos151Rooted

variable {V : Type*} [Fintype V]

/-- No triangle of `B` is all red or all blue. -/
def Good (B K : SimpleGraph V) : Prop :=
  ∀ x y z, B.Adj x y → B.Adj x z → B.Adj y z →
    ¬ (K.Adj x y ∧ K.Adj x z ∧ K.Adj y z) ∧ (K.Adj x y ∨ K.Adj x z ∨ K.Adj y z)

/-- The triangle `a b c` has both colours. -/
def T (K : SimpleGraph V) (a b c : V) : Prop :=
  ¬ (K.Adj a b ∧ K.Adj a c ∧ K.Adj b c) ∧ (K.Adj a b ∨ K.Adj a c ∨ K.Adj b c)

lemma prop1 {p q a b c : Prop} (h1 : ¬ (p ↔ q)) (h2 : a ↔ p) (h3 : b ↔ q) :
    ¬ (a ∧ b ∧ c) ∧ (a ∨ b ∨ c) := by tauto

lemma prop2 {p a b c : Prop} (h1 : a ↔ ¬ p) (h2 : b ↔ p) :
    ¬ (a ∧ b ∧ c) ∧ (a ∨ b ∨ c) := by tauto

lemma T.s12 {K : SimpleGraph V} {a b c : V} (h : T K a b c) : T K b a c := by
  unfold T at *; rw [K.adj_comm b a]; tauto

lemma T.s23 {K : SimpleGraph V} {a b c : V} (h : T K a b c) : T K a c b := by
  unfold T at *; rw [K.adj_comm c b]; tauto

lemma no_k4 {B : SimpleGraph V} (h : B.CliqueFree 4) {a b c d : V}
    (hab : B.Adj a b) (hac : B.Adj a c) (had : B.Adj a d)
    (hbc : B.Adj b c) (hbd : B.Adj b d) (hcd : B.Adj c d) : False := by
  refine h {a, b, c, d} ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hxy
        | assumption
        | (apply SimpleGraph.Adj.symm; assumption)
  · rw [card_insert_of_notMem (by simp [hab.ne, hac.ne, had.ne]),
      card_insert_of_notMem (by simp [hbc.ne, hbd.ne]),
      card_insert_of_notMem (by simp [hcd.ne]), card_singleton]

/-- Degree count: the sum of all degrees is at least `6 * deg w`. -/
lemma count_six (B : SimpleGraph V) (w : V)
    (h4 : ∀ x, B.Adj w x → 4 ≤ B.degree x)
    (hz : ∀ x, B.Adj w x → ∃ z, z ≠ w ∧ ¬ B.Adj w z ∧ B.Adj x z) :
    6 * B.degree w ≤ 2 * B.edgeFinset.card := by
  rw [← B.sum_degrees_eq_twice_card_edges]
  set N := B.neighborFinset w with hN
  set O := (univ : Finset V).filter (fun z => z ≠ w ∧ ¬ B.Adj w z) with hO
  have hNd : N.card = B.degree w := B.card_neighborFinset_eq_degree w
  have h1 : 4 * N.card ≤ ∑ x ∈ N, B.degree x := by
    have := Finset.card_nsmul_le_sum N (fun x => B.degree x) 4
      (fun x hx => h4 x ((B.mem_neighborFinset w x).1 hx))
    simpa [mul_comm] using this
  have h2 : N.card ≤ ∑ z ∈ O, B.degree z := by
    have hsub : N ⊆ O.biUnion (fun z => B.neighborFinset z) := by
      intro x hx
      obtain ⟨z, hzw, hwz, hxz⟩ := hz x ((B.mem_neighborFinset w x).1 hx)
      exact mem_biUnion.2 ⟨z, by simp [hO, hzw, hwz], by simpa using hxz.symm⟩
    calc N.card ≤ _ := card_le_card hsub
      _ ≤ ∑ z ∈ O, (B.neighborFinset z).card := card_biUnion_le
      _ = _ := by simp
  have hd1 : Disjoint N O := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp [hO] at hx'; exact hx'.2 ((B.mem_neighborFinset w x).1 hx)
  have hd2 : w ∉ N ∪ O := by simp [hN, hO]
  have h3 : B.degree w + (∑ x ∈ N, B.degree x + ∑ z ∈ O, B.degree z)
      ≤ ∑ x, B.degree x := by
    rw [← Finset.sum_union hd1, ← Finset.sum_insert (f := fun x => B.degree x) hd2]
    exact Finset.sum_le_sum_of_subset (subset_univ _)
  omega

theorem rooted14 (m : ℕ) : ∀ B : SimpleGraph V, B.edgeFinset.card = m → m ≤ 14 →
    B.CliqueFree 4 → ∀ v : V, ∃ K : SimpleGraph V, (∀ x, ¬ K.Adj v x) ∧ Good B K := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro B hm h14 hB v
  by_cases hone : ∃ x y p, x ≠ v ∧ y ≠ v ∧ B.Adj x y ∧
      ∀ z, B.Adj x z → B.Adj y z → z = p
  · -- an edge away from the root in at most one triangle
    obtain ⟨x, y, p, hxv, hyv, hxy, hp⟩ := hone
    set B' := B.deleteEdges {s(x, y)} with hB'
    have hle : B' ≤ B := B.deleteEdges_le _
    have hlt : B'.edgeFinset.card < m := by
      rw [← hm]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset (edgeFinset_subset_edgeFinset.2 hle)).2
        ⟨s(x, y), by simpa using hxy, by simp [hB']⟩
    obtain ⟨K, hKv, hK⟩ := ih _ hlt B' (by congr!) (by omega) (hB.anti hle) v
    let K' : SimpleGraph V :=
      { Adj := fun a b => a ≠ b ∧ if s(a, b) = s(x, y) then ¬ K.Adj x p else K.Adj a b
        symm := ⟨by
          intro a b h
          refine ⟨h.1.symm, ?_⟩
          rw [Sym2.eq_swap (a := b) (b := a), K.adj_comm b a]; exact h.2⟩
        loopless := ⟨fun a h => h.1 rfl⟩ }
    have keep : ∀ a b, s(a, b) ≠ s(x, y) → (K'.Adj a b ↔ K.Adj a b) := by
      intro a b h
      simp only [K', h, if_false]
      exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
    have new : K'.Adj x y ↔ ¬ K.Adj x p := by simp [K', hxy.ne]
    have hBk : ∀ a b, s(a, b) ≠ s(x, y) → B.Adj a b → B'.Adj a b := by
      intro a b h hab; simp [hB', hab]; simpa using h
    -- triangles through the restored edge
    have thru : ∀ z, B.Adj x z → B.Adj y z → T K' x y z := by
      intro z hxz hyz
      obtain rfl := hp z hxz hyz
      have e : s(x, z) ≠ s(x, y) := by
        intro h; have := (Sym2.congr_right).1 h; exact hyz.ne this.symm
      exact prop2 new (keep x z e)
    refine ⟨K', ?_, ?_⟩
    · intro a h
      have e : s(v, a) ≠ s(x, y) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with h | h
        · exact hxv h.1.symm
        · exact hyv h.1.symm
      exact hKv a ((keep _ _ e).1 h)
    · intro a b c hab hac hbc
      by_cases e1 : s(a, b) = s(x, y)
      · rw [Sym2.eq_iff] at e1
        rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact thru c hac hbc
        · exact (thru c hbc hac).s12
      by_cases e2 : s(a, c) = s(x, y)
      · rw [Sym2.eq_iff] at e2
        rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (thru b hab hbc.symm).s23
        · exact (thru b hbc.symm hab).s12.s23
      by_cases e3 : s(b, c) = s(x, y)
      · rw [Sym2.eq_iff] at e3
        rcases e3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (thru a hab.symm hac.symm).s23.s12
        · exact (thru a hac.symm hab.symm).s12.s23.s12
      rw [keep _ _ e1, keep _ _ e2, keep _ _ e3]
      exact hK a b c (hBk _ _ e1 hab) (hBk _ _ e2 hac) (hBk _ _ e3 hbc)
  push Not at hone
  by_cases hw : ∃ w u, w ≠ v ∧ ¬ B.Adj v w ∧ B.Adj w u
  swap
  · -- every active vertex is in the closed neighbourhood of the root
    push Not at hw
    have act : ∀ a b, a ≠ v → B.Adj a b → B.Adj v a := by
      intro a b ha hab; by_contra h; exact hw a b ha h hab
    let K : SimpleGraph V :=
      { Adj := fun a b => B.Adj a b ∧ a ≠ v ∧ b ≠ v
        symm := ⟨fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun a h => h.1.ne rfl⟩ }
    refine ⟨K, fun x h => h.2.1 rfl, ?_⟩
    intro a b c hab hac hbc
    by_cases ha : a = v
    · subst ha; exact ⟨fun h => h.1.2.1 rfl, Or.inr (Or.inr ⟨hbc, hab.ne', hac.ne'⟩)⟩
    by_cases hb : b = v
    · subst hb; exact ⟨fun h => h.1.2.2 rfl, Or.inr (Or.inl ⟨hac, ha, hbc.ne'⟩)⟩
    by_cases hc : c = v
    · subst hc; exact ⟨fun h => h.2.1.2.2 rfl, Or.inl ⟨hab, ha, hb⟩⟩
    exact (no_k4 hB (act a b ha hab) (act b c hb hbc) (act c a hc hac.symm)
      hab hac hbc).elim
  obtain ⟨w, u, hwv, hvw, hwu⟩ := hw
  by_cases hbip : ∃ side : V → Prop, ∀ x y, B.Adj w x → B.Adj w y → B.Adj x y →
      ¬ (side x ↔ side y)
  · -- recolour the spokes at `w`
    obtain ⟨side, hside⟩ := hbip
    let B' : SimpleGraph V :=
      { Adj := fun a b => B.Adj a b ∧ a ≠ w ∧ b ≠ w
        symm := ⟨fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun a h => h.1.ne rfl⟩ }
    have hle : B' ≤ B := fun a b h => h.1
    have hlt : B'.edgeFinset.card < m := by
      rw [← hm]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset (edgeFinset_subset_edgeFinset.2 hle)).2
        ⟨s(w, u), by simpa using hwu, by simp [B']⟩
    obtain ⟨K, hKv, hK⟩ := ih _ hlt B' (by congr!) (by omega) (hB.anti hle) v
    let K' : SimpleGraph V :=
      { Adj := fun a b => (a ≠ w ∧ b ≠ w ∧ K.Adj a b) ∨
          (B.Adj a b ∧ ((a = w ∧ side b) ∨ (b = w ∧ side a)))
        symm := ⟨by
          rintro a b (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨h2, h1, h3.symm⟩
          · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨by
          rintro a (⟨_, _, h⟩ | ⟨h, _⟩) <;> exact h.ne rfl⟩ }
    have keep : ∀ a b, a ≠ w → b ≠ w → (K'.Adj a b ↔ K.Adj a b) := by
      intro a b ha hb; simp [K', ha, hb]
    have spoke : ∀ a, B.Adj w a → (K'.Adj w a ↔ side a) := by
      intro a ha; have := ha.ne'; simp [K', ha, this]
    have thru : ∀ b c, B.Adj w b → B.Adj w c → B.Adj b c → T K' w b c := by
      intro b c hb hc hbc
      exact prop1 (hside b c hb hc hbc) (spoke b hb) (spoke c hc)
    refine ⟨K', ?_, ?_⟩
    · rintro x (⟨_, _, h⟩ | ⟨h, (⟨h1, _⟩ | ⟨h1, _⟩)⟩)
      · exact hKv x h
      · exact hwv h1.symm
      · subst h1; exact hvw h
    · intro a b c hab hac hbc
      by_cases ha : a = w
      · subst ha; exact thru b c hab hac hbc
      by_cases hb : b = w
      · subst hb; exact (thru a c hab.symm hbc hac).s12
      by_cases hc : c = w
      · subst hc; exact (thru a b hac.symm hbc.symm hab).s12.s23
      rw [keep _ _ ha hb, keep _ _ ha hc, keep _ _ hb hc]
      exact hK a b c ⟨hab, ha, hb⟩ ⟨hac, ha, hc⟩ ⟨hbc, hb, hc⟩
  -- otherwise there are too many edges
  exfalso
  have nv : ∀ x, B.Adj w x → x ≠ v := by
    rintro x hx rfl; exact hvw hx.symm
  -- every link vertex has two link neighbours
  have two : ∀ x, B.Adj w x → ∃ y y', y ≠ y' ∧ B.Adj w y ∧ B.Adj w y' ∧
      B.Adj x y ∧ B.Adj x y' := by
    intro x hx
    obtain ⟨y, h1, h2, _⟩ := hone w x w hwv (nv x hx) hx
    obtain ⟨y', h1', h2', h3'⟩ := hone w x y hwv (nv x hx) hx
    exact ⟨y, y', h3'.symm, h1, h1', h2, h2'⟩
  -- every link vertex has a neighbour outside the closed neighbourhood of `w`
  have out : ∀ x, B.Adj w x → ∃ z, z ≠ w ∧ ¬ B.Adj w z ∧ B.Adj x z := by
    intro x hx
    obtain ⟨y, _, _, hy, _, hxy, _⟩ := two x hx
    obtain ⟨z, hxz, hyz, hzw⟩ := hone x y w (nv x hx) (nv y hy) hxy
    exact ⟨z, hzw, fun h => no_k4 hB hx hy h hxy hxz hyz, hxz⟩
  have deg4 : ∀ x, B.Adj w x → 4 ≤ B.degree x := by
    intro x hx
    obtain ⟨y, y', hne, hy, hy', hxy, hxy'⟩ := two x hx
    obtain ⟨z, hzw, hz, hxz⟩ := out x hx
    have hs : ({w, y, y', z} : Finset V) ⊆ B.neighborFinset x := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rw [mem_neighborFinset]
      rcases ht with rfl | rfl | rfl | rfl
      exacts [hx.symm, hxy, hxy', hxz]
    have hc : ({w, y, y', z} : Finset V).card = 4 := by
      have a1 : w ≠ y := hy.ne
      have a2 : w ≠ y' := hy'.ne
      have a3 : y ≠ z := by rintro rfl; exact hz hy
      have a4 : y' ≠ z := by rintro rfl; exact hz hy'
      rw [card_insert_of_notMem (by simp [a1, a2, hzw.symm]),
        card_insert_of_notMem (by simp [hne, a3]),
        card_insert_of_notMem (by simp [a4]), card_singleton]
    rw [← B.card_neighborFinset_eq_degree, ← hc]; exact card_le_card hs
  have six := count_six B w deg4 out
  have d4 : (B.neighborFinset w).card ≤ 4 := by
    rw [B.card_neighborFinset_eq_degree]; omega
  apply hbip
  refine ⟨fun a => B.Adj u a, ?_⟩
  intro a b ha hb hab hs
  by_cases hua : B.Adj u a
  · exact no_k4 hB hwu ha hb hua (hs.1 hua) hab
  · have hub : ¬ B.Adj u b := fun h => hua (hs.2 h)
    have hau : u ≠ a := by rintro rfl; exact hub hab
    have hbu : u ≠ b := by rintro rfl; exact hua hab.symm
    obtain ⟨y, y', hne, hy, hy', huy, huy'⟩ := two u hwu
    have hs5 : ({u, a, b, y, y'} : Finset V) ⊆ B.neighborFinset w := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rw [mem_neighborFinset]
      rcases ht with rfl | rfl | rfl | rfl | rfl
      exacts [hwu, ha, hb, hy, hy']
    have hc5 : ({u, a, b, y, y'} : Finset V).card = 5 := by
      have b1 : a ≠ y := by rintro rfl; exact hua huy
      have b2 : a ≠ y' := by rintro rfl; exact hua huy'
      have b3 : b ≠ y := by rintro rfl; exact hub huy
      have b4 : b ≠ y' := by rintro rfl; exact hub huy'
      rw [card_insert_of_notMem (by simp [hau, hbu, huy.ne, huy'.ne]),
        card_insert_of_notMem (by simp [hab.ne, b1, b2]),
        card_insert_of_notMem (by simp [b3, b4]),
        card_insert_of_notMem (by simp [hne]), card_singleton]
    have := card_le_card hs5
    omega


/- ## Residual sets of order 34

`Q` is the graph induced on a residual set. `L` is the graph of ambient bare edges in it.
A set is free if it contains no triangle of `Q` and no edge of `L`. -/

def Free (Q L : SimpleGraph V) (S : Finset V) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, ¬ L.Adj x y) ∧
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, Q.Adj x y → Q.Adj x z → Q.Adj y z → False

/-- The comparison graph: the bare edges and the edges of one colour. -/
def Cmp (Q L K : SimpleGraph V) : SimpleGraph V where
  Adj a b := L.Adj a b ∨ (Q.Adj a b ∧ K.Adj a b)
  symm := ⟨fun _ _ h => h.imp (fun h => h.symm) (fun h => ⟨h.1.symm, h.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) (fun h => h.1.ne rfl)⟩

@[simp] lemma cmp_adj {Q L K : SimpleGraph V} {a b : V} :
    (Cmp Q L K).Adj a b ↔ L.Adj a b ∨ (Q.Adj a b ∧ K.Adj a b) := Iff.rfl

section
variable {Q L K : SimpleGraph V}

lemma cmp_triangleFree (hLQ : L ≤ Q)
    (bare : ∀ x y z, L.Adj x y → Q.Adj x z → Q.Adj y z → False)
    (hK : ∀ x y z, Q.Adj x y → Q.Adj x z → Q.Adj y z →
      ¬ (K.Adj x y ∧ K.Adj x z ∧ K.Adj y z)) : (Cmp Q L K).CliqueFree 3 := by
  have le : ∀ a b, (Cmp Q L K).Adj a b → Q.Adj a b := fun a b h =>
    h.elim (fun h => hLQ h) (fun h => h.1)
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.1 hS
  have qab := le _ _ hab
  have qac := le _ _ hac
  have qbc := le _ _ hbc
  have kab : K.Adj a b := hab.elim (fun h => (bare a b c h qac qbc).elim) (fun h => h.2)
  have kac : K.Adj a c := hac.elim (fun h => (bare a c b h qab qbc.symm).elim) (fun h => h.2)
  have kbc : K.Adj b c := hbc.elim
    (fun h => (bare b c a h qab.symm qac.symm).elim) (fun h => h.2)
  exact hK a b c qab qac qbc ⟨kab, kac, kbc⟩

lemma free_of_cmp
    (hK : ∀ x y z, Q.Adj x y → Q.Adj x z → Q.Adj y z →
      (K.Adj x y ∨ K.Adj x z ∨ K.Adj y z)) (S : Finset V)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ (Cmp Q L K).Adj x y) : Free Q L S := by
  refine ⟨fun x hx y hy h => hS x hx y hy (Or.inl h), ?_⟩
  intro x hx y hy z hz hxy hxz hyz
  rcases hK x y z hxy hxz hyz with h | h | h
  exacts [hS x hx y hy (Or.inr ⟨hxy, h⟩), hS x hx z hz (Or.inr ⟨hxz, h⟩),
    hS y hy z hz (Or.inr ⟨hyz, h⟩)]

/-- A neighbourhood is free. -/
lemma free_neighbor (hQ : Q.CliqueFree 4)
    (bare : ∀ x y z, L.Adj x y → Q.Adj x z → Q.Adj y z → False) (v : V) :
    Free Q L (Q.neighborFinset v) := by
  simp only [Free, mem_neighborFinset]
  exact ⟨fun x hx y hy h => bare x y v h hx.symm hy.symm,
    fun x hx y hy z hz h1 h2 h3 => no_k4 hQ hx hy hz h1 h2 h3⟩

/-- A good colouring of the nonbare part is good on all triangles of `Q`. -/
lemma good_lift (bare : ∀ x y z, L.Adj x y → Q.Adj x z → Q.Adj y z → False)
    (hK : Good (Q \ L) K) : Good Q K := by
  intro x y z hxy hxz hyz
  exact hK x y z ⟨hxy, fun h => bare x y z h hxz hyz⟩
    ⟨hxz, fun h => bare x z y h hxy hyz.symm⟩
    ⟨hyz, fun h => bare y z x h hxy.symm hxz.symm⟩

lemma good_compl {B : SimpleGraph V} (hK : Good B K) : Good B Kᶜ := by
  intro x y z hxy hxz hyz
  have := hK x y z hxy hxz hyz
  simp only [compl_adj, ne_eq, hxy.ne, hxz.ne, hyz.ne, not_false_eq_true, true_and]
  tauto

/-- Edge count for the two comparison graphs. -/
lemma cmp_edges (hLQ : L ≤ Q) :
    (Cmp Q L K).edgeFinset.card + (Cmp Q L Kᶜ).edgeFinset.card + (Q \ L).edgeFinset.card
      ≤ 2 * Q.edgeFinset.card := by
  have key : ∀ e : Sym2 V,
      (if e ∈ (Cmp Q L K).edgeFinset then 1 else 0) +
      (if e ∈ (Cmp Q L Kᶜ).edgeFinset then 1 else 0) +
      (if e ∈ (Q \ L).edgeFinset then 1 else 0)
        ≤ 2 * (if e ∈ Q.edgeFinset then 1 else 0) := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      have := @hLQ a b
      by_cases h1 : L.Adj a b <;> by_cases h2 : Q.Adj a b <;> by_cases h3 : K.Adj a b <;>
        simp_all [compl_adj] <;> (try have := h2.ne) <;> simp_all
  have := Finset.sum_le_sum (fun e (_ : e ∈ (univ : Finset (Sym2 V))) => key e)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id] at this
  exact this

/-- **Core exclusion at residual order 34.** The Ramsey inputs are explicit:
`E34` is e(3,9;34) ≥ 129, `R38` is R(3,8) ≤ 29, and `col8` is the colouring of
K4-free graphs of maximum degree at most eight. -/
theorem core_exclusion34 (hcard : Fintype.card V = 34) (hQ : Q.CliqueFree 4) (hLQ : L ≤ Q)
    (bare : ∀ x y z, L.Adj x y → Q.Adj x z → Q.Adj y z → False)
    (no9 : ∀ S, Free Q L S → S.card ≤ 8)
    (E34 : ∀ F : SimpleGraph V, F.CliqueFree 3 →
      (∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ F.Adj x y) → S.card ≤ 8) →
      129 ≤ F.edgeFinset.card)
    (R38 : ∀ F : SimpleGraph V, F.CliqueFree 3 → ∀ S : Finset V, 29 ≤ S.card →
      ∃ T ⊆ S, T.card = 8 ∧ ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y)
    (col8 : ∀ B : SimpleGraph V, B.CliqueFree 4 → (∀ v, B.degree v ≤ 8) →
      ∃ K, Good B K) :
    (Q \ L).edgeFinset.card ≤ 14 ∧ ∀ v, 5 ≤ L.degree v := by
  have deg8 : ∀ v, Q.degree v ≤ 8 := fun v => by
    rw [← Q.card_neighborFinset_eq_degree]; exact no9 _ (free_neighbor hQ bare v)
  have eQ : Q.edgeFinset.card ≤ 136 := by
    have h := Q.sum_degrees_eq_twice_card_edges
    have h' := Finset.sum_le_card_nsmul univ (fun v => Q.degree v) 8 (fun v _ => deg8 v)
    simp only [card_univ, hcard, smul_eq_mul] at h'
    omega
  have big : ∀ K, Good Q K → 129 ≤ (Cmp Q L K).edgeFinset.card := fun K hK =>
    E34 _ (cmp_triangleFree hLQ bare fun x y z a b c => (hK x y z a b c).1)
      (fun S hS => no9 S (free_of_cmp (fun x y z a b c => (hK x y z a b c).2) S hS))
  obtain ⟨K, hK⟩ := col8 Q hQ deg8
  have e14 : (Q \ L).edgeFinset.card ≤ 14 := by
    have h1 := big K hK
    have h2 := big Kᶜ (good_compl hK)
    have h3 := cmp_edges (K := K) hLQ
    omega
  refine ⟨e14, fun v => ?_⟩
  obtain ⟨K', hv, hK'⟩ := rooted14 _ (Q \ L) rfl (by convert e14) (hQ.anti sdiff_le) v
  have gQ := good_lift bare hK'
  by_contra! hlt
  set F := Cmp Q L K' with hF
  have tf : F.CliqueFree 3 :=
    cmp_triangleFree hLQ bare fun x y z a b c => (gQ x y z a b c).1
  have iff : ∀ x, F.Adj v x ↔ L.Adj v x := fun x =>
    ⟨fun h => h.elim id (fun h => (hv x h.2).elim), Or.inl⟩
  set S := (univ \ insert v (L.neighborFinset v)) with hS
  have cS : 29 ≤ S.card := by
    rw [hS, card_sdiff_of_subset (subset_univ _), card_univ, hcard]
    have := card_insert_le v (L.neighborFinset v)
    rw [L.card_neighborFinset_eq_degree] at this
    omega
  obtain ⟨T, hTS, hT8, hT⟩ := R38 F tf S cS
  have hvT : ∀ x ∈ T, x ≠ v ∧ ¬ L.Adj v x := by
    intro x hx
    have := hTS hx
    simpa [hS, not_or] using this
  have nv : v ∉ T := fun h => (hvT v h).1 rfl
  have hfree := free_of_cmp (L := L) (fun x y z a b c => (gQ x y z a b c).2) (insert v T) (by
    intro x hx y hy h
    rw [mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact h.ne rfl
    · exact (hvT y hy).2 ((iff y).1 h)
    · exact (hvT x hx).2 ((iff x).1 h.symm)
    · exact hT x hx y hy h)
  have := no9 _ hfree
  rw [card_insert_of_notMem nv] at this
  omega

end

end Erdos151Rooted
#print axioms Erdos151Rooted.rooted14
#print axioms Erdos151Rooted.core_exclusion34

namespace Erdos151Rooted
open Finset SimpleGraph
open scoped Classical

/- ## Ambient form -/

/-- Order 35: every edge is bare and the graph is 8-regular. -/
theorem equality35 {V : Type*} [Fintype V] {Q L : SimpleGraph V}
    (hcard : Fintype.card V = 35) (hQ : Q.CliqueFree 4) (hLQ : L ≤ Q)
    (bare : ∀ x y z, L.Adj x y → Q.Adj x z → Q.Adj y z → False)
    (no9 : ∀ S, Free Q L S → S.card ≤ 8)
    (E35 : ∀ F : SimpleGraph V, F.CliqueFree 3 →
      (∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ F.Adj x y) → S.card ≤ 8) →
      140 ≤ F.edgeFinset.card)
    (col8 : ∀ B : SimpleGraph V, B.CliqueFree 4 → (∀ v, B.degree v ≤ 8) →
      ∃ K, Good B K) :
    (∀ u v, Q.Adj u v → L.Adj u v) ∧ ∀ v, Q.degree v = 8 := by
  have deg8 : ∀ v, Q.degree v ≤ 8 := fun v => by
    rw [← Q.card_neighborFinset_eq_degree]; exact no9 _ (free_neighbor hQ bare v)
  have hs := Q.sum_degrees_eq_twice_card_edges
  have h' := Finset.sum_le_card_nsmul univ (fun v => Q.degree v) 8 (fun v _ => deg8 v)
  simp only [card_univ, hcard, smul_eq_mul] at h'
  have big : ∀ K, Good Q K → 140 ≤ (Cmp Q L K).edgeFinset.card := fun K hK =>
    E35 _ (cmp_triangleFree hLQ bare fun x y z a b c => (hK x y z a b c).1)
      (fun S hS => no9 S (free_of_cmp (fun x y z a b c => (hK x y z a b c).2) S hS))
  obtain ⟨K, hK⟩ := col8 Q hQ deg8
  have h1 := big K hK
  have h2 := big Kᶜ (good_compl hK)
  have h3 := cmp_edges (K := K) hLQ
  have e0 : (Q \ L).edgeFinset.card = 0 := by omega
  have sum280 : ∑ v, Q.degree v = 280 := by omega
  constructor
  · intro u v huv
    by_contra hn
    have : s(u, v) ∈ (Q \ L).edgeFinset := by simp [huv, hn]
    rw [card_eq_zero.1 e0] at this
    simp at this
  · intro v
    by_contra hne
    have hlt : ∑ v, Q.degree v < ∑ _v : V, 8 :=
      Finset.sum_lt_sum (fun v _ => deg8 v) ⟨v, mem_univ v, lt_of_le_of_ne (deg8 v) hne⟩
    simp [hcard] at hlt
    omega

variable {V : Type} [Fintype V] (G : SimpleGraph V)

def Bare (x y : V) : Prop := G.Adj x y ∧ ∀ z, G.Adj x z → G.Adj y z → False

def FreeA (S : Finset V) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, ¬ Bare G x y) ∧
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → G.Adj y z → False

def bareOn (R : Finset V) : SimpleGraph R where
  Adj a b := Bare G a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun z h1 h2 => h.2 z h2 h1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def adjOn (R : Finset V) : SimpleGraph R where
  Adj a b := G.Adj a b
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

@[simp] lemma bareOn_adj (R : Finset V) (a b : R) : (bareOn G R).Adj a b ↔ Bare G a b := Iff.rfl
@[simp] lemma adjOn_adj (R : Finset V) (a b : R) : (adjOn G R).Adj a b ↔ G.Adj a b := Iff.rfl

/-- `Ram m k`: a triangle-free graph on at least `m` vertices has an independent `k`-set. -/
def Ram (m k : ℕ) : Prop := ∀ (W : Type) [Fintype W] (F : SimpleGraph W), m ≤ Fintype.card W →
  F.CliqueFree 3 → ∃ T : Finset W, T.card = k ∧ ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y

/-- `MinE m k e`: triangle-free, `m` vertices, no independent `k+1`-set: at least `e` edges. -/
def MinE (m k e : ℕ) : Prop := ∀ (W : Type) [Fintype W] (F : SimpleGraph W),
  Fintype.card W = m → F.CliqueFree 3 →
  (∀ S : Finset W, (∀ x ∈ S, ∀ y ∈ S, ¬ F.Adj x y) → S.card ≤ k) → e ≤ F.edgeFinset.card

/-- K4-free graphs of maximum degree at most eight have good colourings. -/
def Col8 : Prop := ∀ (W : Type) [Fintype W] (B : SimpleGraph W), B.CliqueFree 4 →
  (∀ v, B.degree v ≤ 8) → ∃ K, Good B K

variable {G}

lemma Ram.on {m k : ℕ} (h : Ram m k) {F : SimpleGraph V} (S : Finset V) (hS : m ≤ S.card)
    (tf : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, F.Adj x y → F.Adj x z → F.Adj y z → False) :
    ∃ T ⊆ S, T.card = k ∧ ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y := by
  obtain ⟨T, hT, hi⟩ := h S (adjOn F S) (by simpa using hS) (by
    intro U hU
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.1 hU
    exact tf a a.2 b b.2 c c.2 hab hac hbc)
  refine ⟨T.map (Function.Embedding.subtype _), ?_, by simpa using hT, ?_⟩
  · intro x hx; simp at hx; exact hx.1
  · intro x hx y hy
    simp at hx hy
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    exact hi _ hx2 _ hy2

lemma adjOn_k4 (hG : G.CliqueFree 4) (R : Finset V) : (adjOn G R).CliqueFree 4 := by
  intro U hU
  rw [isNClique_iff] at hU
  refine hG (U.map (Function.Embedding.subtype _)) ?_
  rw [isNClique_iff]
  refine ⟨?_, by simpa using hU.2⟩
  intro x hx y hy hne
  simp at hx hy
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  exact hU.1 hx2 hy2 (by simpa using hne)

lemma no9_on {R : Finset V} {k : ℕ} (h : ∀ S ⊆ R, FreeA G S → S.card ≤ k) (S : Finset R)
    (hS : Free (adjOn G R) (bareOn G R) S) : S.card ≤ k := by
  have := h (S.map (Function.Embedding.subtype _)) (by
    intro x hx; simp at hx; exact hx.1) (by
    constructor
    · intro x hx y hy
      simp at hx hy
      obtain ⟨_, hx2⟩ := hx
      obtain ⟨_, hy2⟩ := hy
      exact hS.1 _ hx2 _ hy2
    · intro x hx y hy z hz
      simp at hx hy hz
      obtain ⟨_, hx2⟩ := hx
      obtain ⟨_, hy2⟩ := hy
      obtain ⟨_, hz2⟩ := hz
      exact hS.2 _ hx2 _ hy2 _ hz2)
  simpa using this

lemma bareOn_le (R : Finset V) : bareOn G R ≤ adjOn G R := fun _ _ h => h.1

lemma bareOn_bare (R : Finset V) : ∀ x y z, (bareOn G R).Adj x y → (adjOn G R).Adj x z →
    (adjOn G R).Adj y z → False := fun _ _ z h h1 h2 => h.2 z h1 h2

theorem residual34 (hG : G.CliqueFree 4) {R : Finset V} (hR : R.card = 34)
    (no9 : ∀ S ⊆ R, FreeA G S → S.card ≤ 8)
    (E34 : MinE 34 8 129) (R38 : Ram 29 8) (col : Col8) (v : V) (hv : v ∈ R) :
    5 ≤ (R.filter (fun u => Bare G v u)).card := by
  have key := (core_exclusion34 (Q := adjOn G R) (L := bareOn G R) (by simpa using hR)
    (adjOn_k4 hG R) (bareOn_le R) (bareOn_bare R) (no9_on no9)
    (E34 R · (by simpa using hR)) (fun F hF S hS => R38.on S hS (by
      intro x _ y _ z _ h1 h2 h3
      exact hF {x, y, z} (is3Clique_iff.2 ⟨x, y, z, h1, h2, h3, rfl⟩)))
    (col R)).2 ⟨v, hv⟩
  rw [← card_neighborFinset_eq_degree] at key
  refine key.trans ?_
  rw [← card_map (Function.Embedding.subtype _)]
  apply card_le_card
  intro x hx
  simp at hx
  simp [hx]

theorem residual35 (hG : G.CliqueFree 4) {R : Finset V} (hR : R.card = 35)
    (no9 : ∀ S ⊆ R, FreeA G S → S.card ≤ 8)
    (E35 : MinE 35 8 140) (col : Col8) :
    (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → Bare G u v) ∧
    ∀ v ∈ R, (R.filter (fun u => G.Adj v u)).card = 8 := by
  obtain ⟨h1, h2⟩ := equality35 (Q := adjOn G R) (L := bareOn G R) (by simpa using hR)
    (adjOn_k4 hG R) (bareOn_le R) (bareOn_bare R) (no9_on no9)
    (E35 R · (by simpa using hR)) (col R)
  refine ⟨fun u hu v hv h => h1 ⟨u, hu⟩ ⟨v, hv⟩ h, fun v hv => ?_⟩
  rw [← h2 ⟨v, hv⟩, ← card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp [and_comm]

lemma FreeA.mono {S T : Finset V} (h : FreeA G T) (hS : S ⊆ T) : FreeA G S :=
  ⟨fun x hx y hy => h.1 x (hS hx) y (hS hy),
   fun x hx y hy z hz => h.2 x (hS hx) y (hS hy) z (hS hz)⟩

lemma freeA_of_indep {T : Finset V} (h : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) : FreeA G T :=
  ⟨fun x hx y hy hb => h x hx y hy hb.1, fun x hx y hy _ _ hb _ _ => h x hx y hy hb⟩

/-- Adjoin anchors `A` that see `T` only inside `Z`. -/
lemma union_free {T A Z : Finset V} (hT : FreeA G T) (hAZ : FreeA G (A ∪ Z))
    (anti : ∀ t ∈ T, t ∉ Z → ∀ a ∈ A, ¬ G.Adj t a) : FreeA G (T ∪ A) := by
  have cl : ∀ x ∈ T ∪ A, ∀ y ∈ T ∪ A, G.Adj x y → (x ∈ T ∧ x ∉ Z) → y ∈ T := by
    intro x _ y hy hxy hx
    rcases mem_union.1 hy with h | h
    · exact h
    · exact (anti x hx.1 hx.2 y h hxy).elim
  have cl2 : ∀ x ∈ T ∪ A, ¬ (x ∈ T ∧ x ∉ Z) → x ∈ A ∪ Z := by
    intro x hx h
    rw [mem_union] at hx ⊢
    tauto
  constructor
  · intro x hx y hy hb
    by_cases h1 : x ∈ T ∧ x ∉ Z
    · exact hT.1 x h1.1 y (cl x hx y hy hb.1 h1) hb
    by_cases h2 : y ∈ T ∧ y ∉ Z
    · exact hT.1 x (cl y hy x hx hb.1.symm h2) y h2.1 hb
    exact hAZ.1 x (cl2 x hx h1) y (cl2 y hy h2) hb
  · intro x hx y hy z hz hxy hxz hyz
    by_cases h1 : x ∈ T ∧ x ∉ Z
    · exact hT.2 x h1.1 y (cl x hx y hy hxy h1) z (cl x hx z hz hxz h1) hxy hxz hyz
    by_cases h2 : y ∈ T ∧ y ∉ Z
    · exact hT.2 x (cl y hy x hx hxy.symm h2) y h2.1 z (cl y hy z hz hyz h2) hxy hxz hyz
    by_cases h3 : z ∈ T ∧ z ∉ Z
    · exact hT.2 x (cl z hz x hx hxz.symm h3) y (cl z hz y hy hyz.symm h3) z h3.1 hxy hxz hyz
    exact hAZ.2 x (cl2 x hx h1) y (cl2 y hy h2) z (cl2 z hz h3) hxy hxz hyz

/-- One eligible vertex outside a residual of order 35 gives a free 13-set. -/
theorem augment35 (hG : G.CliqueFree 4) {R A : Finset V} (hR : R.card = 35) (hA : A.card = 4)
    (anti : ∀ r ∈ R, ∀ a ∈ A, ¬ G.Adj r a) (dis : Disjoint R A)
    {z : V} (hz : z ∉ R ∪ A) (hAz : FreeA G (A ∪ {z}))
    (E35 : MinE 35 8 140) (R39 : Ram 36 9) (col : Col8) :
    ∃ U, FreeA G U ∧ 13 ≤ U.card := by
  rw [mem_union, not_or] at hz
  have fin : ∀ T ⊆ insert z R, T.card = 9 → FreeA G T → ∃ U, FreeA G U ∧ 13 ≤ U.card := by
    intro T hT h9 hf
    refine ⟨T ∪ A, union_free hf hAz ?_, ?_⟩
    · intro t ht htz a ha
      have := hT ht
      rw [mem_insert] at this
      rcases this with rfl | h
      · exact (htz (mem_singleton_self _)).elim
      · exact anti t h a ha
    · rw [card_union_of_disjoint, h9, hA]
      refine disjoint_of_subset_left hT ?_
      rw [disjoint_insert_left]; exact ⟨hz.2, dis⟩
  by_cases no9 : ∀ S ⊆ R, FreeA G S → S.card ≤ 8
  · obtain ⟨hb, _⟩ := residual35 hG hR no9 E35 col
    have tf : ∀ x ∈ insert z R, ∀ y ∈ insert z R, ∀ w ∈ insert z R,
        G.Adj x y → G.Adj x w → G.Adj y w → False := by
      intro x hx y hy w hw h1 h2 h3
      rw [mem_insert] at hx hy hw
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · exact h1.ne rfl
        rcases hw with rfl | hw
        · exact h2.ne rfl
        exact (hb y hy w hw h3).2 x h1.symm h2.symm
      rcases hy with rfl | hy
      · rcases hw with rfl | hw
        · exact h3.ne rfl
        exact (hb x hx w hw h2).2 y h1 h3.symm
      exact (hb x hx y hy h1).2 w h2 h3
    obtain ⟨T, hT, h9, hi⟩ := R39.on (F := G) (insert z R)
      (by rw [card_insert_of_notMem hz.1, hR]) tf
    exact fin T hT h9 (freeA_of_indep hi)
  · push Not at no9
    obtain ⟨S, hS, hf, h8⟩ := no9
    obtain ⟨T, hT, h9⟩ := exists_subset_card_eq (show 9 ≤ S.card by omega)
    exact fin T ((hT.trans hS).trans (subset_insert _ _)) h9 (hf.mono hT)

/-- Two eligible vertices outside a residual of order 34 give a free 13-set. -/
theorem augment34 (hG : G.CliqueFree 4) {R A : Finset V} (hR : R.card = 34) (hA : A.card = 4)
    (anti : ∀ r ∈ R, ∀ a ∈ A, ¬ G.Adj r a) (dis : Disjoint R A)
    {z w : V} (hz : z ∉ R ∪ A) (hw : w ∉ R ∪ A) (hzw : z ≠ w)
    (hAz : FreeA G (A ∪ {z})) (hAw : FreeA G (A ∪ {w}))
    (E35 : MinE 35 8 140) (R37 : Ram 23 7) (col : Col8) :
    ∃ U, FreeA G U ∧ 13 ≤ U.card := by
  rw [mem_union, not_or] at hz hw
  have step : ∀ y, y ∉ R → y ∉ A → FreeA G (A ∪ {y}) →
      (∃ U, FreeA G U ∧ 13 ≤ U.card) ∨
      ((∀ u ∈ insert y R, ∀ v ∈ insert y R, G.Adj u v → Bare G u v) ∧
       ∀ v ∈ insert y R, ((insert y R).filter (fun u => G.Adj v u)).card = 8) := by
    intro y hyR hyA hAy
    by_cases no9 : ∀ S ⊆ insert y R, FreeA G S → S.card ≤ 8
    · exact Or.inr (residual35 hG (by rw [card_insert_of_notMem hyR, hR]) no9 E35 col)
    · left
      push Not at no9
      obtain ⟨S, hS, hf, h8⟩ := no9
      refine ⟨S ∪ A, union_free hf hAy ?_, ?_⟩
      · intro t ht htz a ha
        have := hS ht
        rw [mem_insert] at this
        rcases this with rfl | h
        · exact (htz (mem_singleton_self _)).elim
        · exact anti t h a ha
      · rw [card_union_of_disjoint, hA]
        · omega
        refine disjoint_of_subset_left hS ?_
        rw [disjoint_insert_left]; exact ⟨hyA, dis⟩
  rcases step z hz.1 hz.2 hAz with h | ⟨bz, dz⟩
  · exact h
  rcases step w hw.1 hw.2 hAw with h | ⟨bw, dw⟩
  · exact h
  -- adjacency to `z` is determined by the degree inside `R`
  have char : ∀ y, y ∉ R →
      (∀ v ∈ insert y R, ((insert y R).filter (fun u => G.Adj v u)).card = 8) →
      ∀ r ∈ R, (G.Adj r y ↔ (R.filter (fun u => G.Adj r u)).card = 7) := by
    intro y hy d r hr
    have := d r (mem_insert_of_mem hr)
    rw [filter_insert] at this
    by_cases h : G.Adj r y
    · rw [if_pos h, card_insert_of_notMem (by simp [hy])] at this
      simp [h]; omega
    · rw [if_neg h] at this
      simp [h]; omega
  have same : ∀ r ∈ R, (G.Adj r z ↔ G.Adj r w) := fun r hr =>
    (char z hz.1 dz r hr).trans (char w hw.1 dw r hr).symm
  set N := R.filter (fun u => G.Adj z u) with hN
  have cN : N.card = 8 := by
    have := dz z (mem_insert_self _ _)
    rwa [filter_insert, if_neg (G.loopless.irrefl z)] at this
  have nzw : ¬ G.Adj z w := by
    intro h
    obtain ⟨r, hr⟩ := card_pos.1 (show 0 < N.card by omega)
    rw [hN, mem_filter] at hr
    exact (bz z (mem_insert_self _ _) r (mem_insert_of_mem hr.1) hr.2).2 w h
      ((same r hr.1).1 hr.2.symm)
  obtain ⟨T, hT, h7, hi⟩ := R37.on (F := G) (R \ N)
    (by rw [card_sdiff_of_subset (filter_subset _ _), hR, cN]; omega)
    (by
      intro x hx y hy u hu h1 h2 h3
      exact (bz x (mem_insert_of_mem (mem_sdiff.1 hx).1) y
        (mem_insert_of_mem (mem_sdiff.1 hy).1) h1).2 u h2 h3)
  have hTR : ∀ t ∈ T, t ∈ R ∧ ¬ G.Adj t z ∧ ¬ G.Adj t w := by
    intro t ht
    have h := mem_sdiff.1 (hT ht)
    have h1 : ¬ G.Adj t z := fun h' => h.2 (by rw [hN, mem_filter]; exact ⟨h.1, h'.symm⟩)
    exact ⟨h.1, h1, fun h' => h1 ((same t h.1).2 h')⟩
  have hind : ∀ x ∈ insert z (insert w T), ∀ y ∈ insert z (insert w T), ¬ G.Adj x y := by
    intro x hx y hy h
    simp only [mem_insert] at hx hy
    rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
    · exact h.ne rfl
    · exact nzw h
    · exact (hTR y hy).2.1 h.symm
    · exact nzw h.symm
    · exact h.ne rfl
    · exact (hTR y hy).2.2 h.symm
    · exact (hTR x hx).2.1 h
    · exact (hTR x hx).2.2 h
    · exact hi x hx y hy h
  -- `A` with both `z` and `w` is free
  have hAzw : FreeA G (A ∪ {z, w}) := by
    have := union_free (T := A ∪ {z}) (A := {w}) (Z := A) hAz
      (by rw [union_comm]; exact hAw) (by
        intro t ht htA a ha
        rw [mem_singleton] at ha; subst ha
        rw [mem_union, mem_singleton] at ht
        rcases ht with ht | rfl
        · exact (htA ht).elim
        · exact nzw)
    refine this.mono ?_
    intro x; simp
  refine ⟨insert z (insert w T) ∪ A, union_free (Z := {z, w}) (freeA_of_indep hind) hAzw ?_, ?_⟩
  · intro t ht htz a ha
    simp only [mem_insert, mem_singleton, not_or] at ht htz
    have : t ∈ T := by tauto
    exact anti t (hTR t this).1 a ha
  · have wT : w ∉ T := fun h => hw.1 (hTR w h).1
    have zT : z ∉ insert w T := by
      rw [mem_insert, not_or]; exact ⟨hzw, fun h => hz.1 (hTR z h).1⟩
    have dj : Disjoint (insert z (insert w T)) A := by
      rw [disjoint_insert_left, disjoint_insert_left]
      exact ⟨hz.2, hw.2, disjoint_of_subset_left (fun t ht => (hTR t ht).1) dis⟩
    rw [card_union_of_disjoint dj, card_insert_of_notMem zT, card_insert_of_notMem wT, h7, hA]

/-- The residual set of a star with centre `b`, leaves `L`, kept centre list `J` and kept
leaf lists `E`. -/
noncomputable def Resid (G : SimpleGraph V) (b : V) (L J : Finset V) (E : V → Finset V) : Finset V :=
  univ.filter (fun r => r ≠ b ∧ r ∉ L ∧ (G.Adj b r → r ∈ J) ∧
    ∀ x ∈ L, ¬ G.Adj b r → G.Adj x r → r ∈ E x)

/-- **Star theorem.** On at least 61 vertices, a core star leaves at most 33 residual
vertices when every free set has at most 12 vertices. `W` is the set of core vertices. -/
theorem star_residual_le (hG : G.CliqueFree 4) (hn : 61 ≤ Fintype.card V)
    (no13 : ∀ U, FreeA G U → U.card ≤ 12)
    (W : Finset V) (hW : ∀ v ∈ W, (univ.filter (fun u => Bare G v u)).card ≤ 4)
    (b : V) (L J : Finset V) (E : V → Finset V) (hL3 : L.card = 3) (hLJ : L ⊆ J)
    (hJW : J ⊆ W) (hJb : ∀ x ∈ J, G.Adj b x ∧ ¬ Bare G b x)
    (hJi : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y)
    (hEW : ∀ x ∈ L, E x ⊆ W) (hEx : ∀ x ∈ L, ∀ y ∈ E x, ¬ Bare G x y)
    (hEi : ∀ x ∈ L, ∀ y ∈ E x, ∀ z ∈ E x, ¬ G.Adj y z)
    (E34 : MinE 34 8 129) (E35 : MinE 35 8 140) (R37 : Ram 23 7) (R38 : Ram 29 8)
    (R39 : Ram 36 9) (col : Col8) : (Resid G b L J E).card ≤ 33 := by
  by_contra! hbig
  set R := Resid G b L J E with hRdef
  have memR : ∀ r ∈ R, r ≠ b ∧ r ∉ L ∧ (G.Adj b r → r ∈ J) ∧
      ∀ x ∈ L, ¬ G.Adj b r → G.Adj x r → r ∈ E x := by
    intro r hr; simpa [hRdef, Resid] using hr
  -- neighbours of a leaf inside the residual
  have leafN : ∀ r ∈ R, ∀ x ∈ L, G.Adj x r → r ∈ E x := by
    intro r hr x hx hxr
    obtain ⟨_, _, h3, h4⟩ := memR r hr
    by_cases hb : G.Adj b r
    · exact (hJi x (hLJ hx) r (h3 hb) hxr).elim
    · exact h4 x hx hb hxr
  have hbL : b ∉ L := fun h => (hJb b (hLJ h)).1.ne rfl
  set A := insert b L with hAdef
  have hA4 : A.card = 4 := by rw [hAdef, card_insert_of_notMem hbL, hL3]
  -- anchors with a compatible free set
  have ext : ∀ S, FreeA G S → b ∉ S → Disjoint S L →
      (∀ s ∈ S, G.Adj b s → s ∈ J) →
      (∀ s ∈ S, ∀ x ∈ L, G.Adj x s → ¬ Bare G x s) →
      (∀ s ∈ S, ∀ t ∈ S, ∀ x ∈ L, G.Adj x s → G.Adj x t → ¬ G.Adj s t) →
      FreeA G (S ∪ A) := by
    intro S hS hbS hSL h1 h2 h3
    have bsym : ∀ {x y}, Bare G x y → Bare G y x :=
      fun h => ⟨h.1.symm, fun z a c => h.2 z c a⟩
    have mem : ∀ x ∈ S ∪ A, x ∈ S ∨ x = b ∨ x ∈ L := by
      intro x hx; simp only [hAdef, mem_union, mem_insert] at hx; exact hx
    have inJ : ∀ x ∈ S ∪ A, G.Adj b x → x ∈ J := by
      intro x hx hbx
      rcases mem x hx with h | rfl | h
      · exact h1 x h hbx
      · exact (hbx.ne rfl).elim
      · exact hLJ h
    have tb : ∀ y ∈ S ∪ A, ∀ z ∈ S ∪ A, G.Adj b y → G.Adj b z → ¬ G.Adj y z :=
      fun y hy z hz h h' => hJi y (inJ y hy h) z (inJ z hz h')
    have leafS : ∀ x ∈ L, ∀ y ∈ S ∪ A, y ≠ b → G.Adj x y → y ∈ S := by
      intro x hx y hy hyb hxy
      rcases mem y hy with h | h | h
      · exact h
      · exact (hyb h).elim
      · exact (hJi x (hLJ hx) y (hLJ h) hxy).elim
    have tl : ∀ x ∈ L, ∀ y ∈ S ∪ A, ∀ z ∈ S ∪ A, G.Adj x y → G.Adj x z → ¬ G.Adj y z := by
      intro x hx y hy z hz hxy hxz hyz
      have hxm : x ∈ S ∪ A := by simp [hAdef, hx]
      by_cases hyb : y = b
      · subst hyb; exact tb x hxm z hz hxy.symm hyz hxz
      by_cases hzb : z = b
      · subst hzb; exact tb x hxm y hy hxz.symm hyz.symm hxy
      exact h3 y (leafS x hx y hy hyb hxy) z (leafS x hx z hz hzb hxz) x hx hxy hxz hyz
    have bl : ∀ x ∈ L, ∀ y ∈ S ∪ A, ¬ Bare G x y := by
      intro x hx y hy hb
      by_cases hyb : y = b
      · subst hyb; exact (hJb x (hLJ hx)).2 (bsym hb)
      · exact h2 y (leafS x hx y hy hyb hb.1) x hx hb.1 hb
    constructor
    · intro x hx y hy hb
      rcases mem x hx with hxS | rfl | hxL
      · rcases mem y hy with hyS | rfl | hyL
        · exact hS.1 x hxS y hyS hb
        · exact (hJb x (inJ x hx hb.1.symm)).2 (bsym hb)
        · exact bl y hyL x hx (bsym hb)
      · exact (hJb y (inJ y hy hb.1)).2 hb
      · exact bl x hxL y hy hb
    · intro x hx y hy z hz hxy hxz hyz
      rcases mem x hx with hxS | rfl | hxL
      · rcases mem y hy with hyS | rfl | hyL
        · rcases mem z hz with hzS | rfl | hzL
          · exact hS.2 x hxS y hyS z hzS hxy hxz hyz
          · exact tb x hx y hy hxz.symm hyz.symm hxy
          · exact tl z hzL x hx y hy hxz.symm hyz.symm hxy
        · exact tb x hx z hz hxy.symm hyz hxz
        · exact tl y hyL x hx z hz hxy.symm hyz hxz
      · exact tb y hy z hz hxy hxz hyz
      · exact tl x hxL y hy z hz hxy hxz hyz
  -- residual free sets have at most eight vertices
  have no9 : ∀ S ⊆ R, FreeA G S → S.card ≤ 8 := by
    intro S hS hf
    have hbS : b ∉ S := fun h => (memR b (hS h)).1 rfl
    have hSL : Disjoint S L := disjoint_left.2 fun s hs hl => (memR s (hS hs)).2.1 hl
    have := no13 _ (ext S hf hbS hSL (fun s hs => (memR s (hS hs)).2.2.1)
      (fun s hs x hx h => hEx x hx s (leafN s (hS hs) x hx h))
      (fun s hs t ht x hx h h' => hEi x hx s (leafN s (hS hs) x hx h) t
        (leafN t (hS ht) x hx h')))
    rw [card_union_of_disjoint, hA4] at this
    · omega
    · rw [hAdef, disjoint_insert_right]; exact ⟨hbS, hSL⟩
  -- a vertex outside the closed neighbourhood of `b` and the bare neighbourhoods of leaves
  set N1 := insert b (univ.filter (fun u => G.Adj b u)) ∪
    L.biUnion (fun x => univ.filter (fun u => Bare G x u)) with hN1
  have cN1 : N1.card ≤ 25 := by
    have h12 : (univ.filter (fun u => G.Adj b u)).card ≤ 12 := by
      refine no13 _ ⟨?_, ?_⟩
      · intro x hx y hy hb
        simp at hx hy; exact hb.2 b hx.symm hy.symm
      · intro x hx y hy z hz h1 h2 h3
        simp at hx hy hz
        exact no_k4 hG hx hy hz h1 h2 h3
    have h4 : (L.biUnion (fun x => univ.filter (fun u => Bare G x u))).card ≤ L.card * 4 :=
      card_biUnion_le_card_mul _ _ _ fun x hx => hW x (hJW (hLJ hx))
    have := card_union_le (insert b (univ.filter (fun u => G.Adj b u)))
      (L.biUnion (fun x => univ.filter (fun u => Bare G x u)))
    have := card_insert_le b (univ.filter (fun u => G.Adj b u))
    rw [hL3] at h4
    rw [hN1]; omega
  have elig : ∀ z, z ∉ N1 → z ∉ A ∧ FreeA G (A ∪ {z}) := by
    intro z hz
    simp only [hN1, mem_union, mem_insert, mem_filter, mem_univ, true_and, mem_biUnion,
      not_or, not_exists, not_and] at hz
    obtain ⟨⟨hzb, hbz⟩, hzL⟩ := hz
    have hzL' : z ∉ L := fun h => hbz (hJb z (hLJ h)).1
    refine ⟨by simp [hAdef, hzb, hzL'], ?_⟩
    rw [union_comm]
    refine ext {z} (freeA_of_indep ?_) ?_ ?_ ?_ ?_ ?_
    · intro x hx y hy h
      rw [mem_singleton] at hx hy; subst hx; subst hy; exact h.ne rfl
    · rw [mem_singleton]; exact fun h => hzb h.symm
    · rw [disjoint_singleton_left]; exact hzL'
    · intro s hs h; rw [mem_singleton] at hs; subst hs; exact (hbz h).elim
    · intro s hs x hx _; rw [mem_singleton] at hs; subst hs; exact hzL x hx
    · intro s hs t ht x hx _ _ h
      rw [mem_singleton] at hs ht; subst hs; subst ht; exact h.ne rfl
  -- a residual disjoint from the core is anticomplete to the anchors
  have antiOf : ∀ R' ⊆ R, (∀ v ∈ R', v ∉ W) → ∀ r ∈ R', ∀ a ∈ A, ¬ G.Adj r a := by
    intro R' hR' hw r hr a ha h
    rw [hAdef, mem_insert] at ha
    rcases ha with rfl | ha
    · exact hw r hr (hJW ((memR r (hR' hr)).2.2.1 h.symm))
    · exact hw r hr (hEW a ha (leafN r (hR' hr) a ha h.symm))
  have disOf : ∀ R' ⊆ R, Disjoint R' A := by
    intro R' hR'
    rw [hAdef, disjoint_insert_right]
    exact ⟨fun h => (memR b (hR' h)).1 rfl,
      disjoint_left.2 fun s hs hl => (memR s (hR' hs)).2.1 hl⟩
  have fin : (∃ U, FreeA G U ∧ 13 ≤ U.card) → False := by
    rintro ⟨U, hU, hc⟩; have := no13 U hU; omega
  rcases (show R.card = 34 ∨ 35 ≤ R.card by omega) with h34 | h35
  · have hw : ∀ v ∈ R, v ∉ W := by
      intro v hv hvW
      have h5 := residual34 hG h34 no9 E34 R38 col v hv
      have h4 := hW v hvW
      have := card_le_card (filter_subset_filter (fun u => Bare G v u) (subset_univ R))
      omega
    have hc : 2 ≤ (univ \ (N1 ∪ R)).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
      have := card_union_le N1 R
      omega
    obtain ⟨z, hz, w, hw', hne⟩ := one_lt_card.1 (show 1 < (univ \ (N1 ∪ R)).card by omega)
    simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or] at hz hw'
    obtain ⟨za, zf⟩ := elig z hz.1
    obtain ⟨wa, wf⟩ := elig w hw'.1
    exact fin (augment34 hG h34 hA4 (antiOf R subset_rfl hw) (disOf R subset_rfl)
      (by simp [hz.2, za]) (by simp [hw'.2, wa]) hne zf wf E35 R37 col)
  · obtain ⟨R', hR', h35'⟩ := exists_subset_card_eq h35
    have no9' : ∀ S ⊆ R', FreeA G S → S.card ≤ 8 := fun S hS => no9 S (hS.trans hR')
    obtain ⟨r1, r2⟩ := residual35 hG h35' no9' E35 col
    have hw : ∀ v ∈ R', v ∉ W := by
      intro v hv hvW
      have h8 := r2 v hv
      have h4 := hW v hvW
      have : (R'.filter (fun u => G.Adj v u)).card ≤
          (univ.filter (fun u => Bare G v u)).card := by
        apply card_le_card
        intro u hu
        rw [mem_filter] at hu
        simp [r1 v hv u hu.1 hu.2]
      omega
    have hc : 0 < (univ \ (N1 ∪ R')).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
      have := card_union_le N1 R'
      omega
    obtain ⟨z, hz⟩ := card_pos.1 hc
    simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or] at hz
    obtain ⟨za, zf⟩ := elig z hz.1
    exact fin (augment35 hG h35' hA4 (antiOf R' hR' hw) (disOf R' hR')
      (by simp [hz.2, za]) zf E35 R39 col)

/- ## The charge inequality -/

/-- Number of common neighbours. -/
noncomputable def cod (G : SimpleGraph V) (b x : V) : ℕ :=
  (univ.filter (fun u => G.Adj b u ∧ G.Adj x u)).card

/-- Number of core neighbours that can be kept at a leaf of codegree `d`. -/
def keep (d : ℕ) : ℕ := if d ≤ 4 then 2 else if d ≤ 6 then 1 else 0

lemma deleted_card (G : SimpleGraph V) (b : V) (L J : Finset V) (E : V → Finset V)
    (hLJ : L ⊆ J) (hJb : ∀ x ∈ J, G.Adj b x)
    (hE : ∀ x ∈ L, ∀ y ∈ E x, G.Adj x y ∧ y ≠ b ∧ ¬ G.Adj b y) :
    Fintype.card V + J.card + ∑ x ∈ L, (cod G b x + (E x).card) ≤
      (Resid G b L J E).card + 1 + L.card + (univ.filter (fun u => G.Adj b u)).card
        + ∑ x ∈ L, ((univ.filter (fun u => G.Adj x u)).card - 1) := by
  set Nb := univ.filter (fun u => G.Adj b u) with hNb
  let Y : V → Finset V := fun x => univ.filter (fun u => G.Adj x u ∧ u ≠ b ∧ ¬ G.Adj b u)
  have cover : (univ : Finset V) ⊆ Resid G b L J E ∪
      ({b} ∪ ((Nb \ (J \ L)) ∪ L.biUnion (fun x => Y x \ E x))) := by
    intro r _
    by_contra h
    simp only [mem_union, mem_singleton, mem_sdiff, mem_biUnion, Resid, mem_filter, mem_univ,
      true_and, not_or, not_and, not_exists, hNb, Y, not_not] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hrL : r ∉ L := fun hr => h3 (hJb r (hLJ hr)) (fun _ => hr)
    refine h1 h2 hrL (fun hb => by_contra fun hJ => h3 hb (fun h => (hJ h).elim)) ?_
    intro x hx hb hxr
    exact h4 x hx ⟨hxr, h2, hb⟩
  have c1 := card_le_card cover
  rw [card_univ] at c1
  have c2 := card_union_le (Resid G b L J E)
    ({b} ∪ ((Nb \ (J \ L)) ∪ L.biUnion (fun x => Y x \ E x)))
  have c3 := card_union_le {b} ((Nb \ (J \ L)) ∪ L.biUnion (fun x => Y x \ E x))
  have c4 := card_union_le (Nb \ (J \ L)) (L.biUnion (fun x => Y x \ E x))
  have hJN : J \ L ⊆ Nb := by
    intro x hx; simp [hNb, hJb x (mem_sdiff.1 hx).1]
  have c5 := card_sdiff_add_card_eq_card hJN
  have c6 := card_sdiff_add_card_eq_card hLJ
  have c7 : (L.biUnion (fun x => Y x \ E x)).card ≤ ∑ x ∈ L, (Y x \ E x).card := card_biUnion_le
  have c8 : ∑ x ∈ L, (cod G b x + (E x).card) + ∑ x ∈ L, (Y x \ E x).card ≤
      ∑ x ∈ L, ((univ.filter (fun u => G.Adj x u)).card - 1) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have hEY : E x ⊆ Y x := by
      intro y hy; have := hE x hx y hy; simp [Y, this]
    have a1 := card_sdiff_add_card_eq_card hEY
    have hbx := hJb x (hLJ hx)
    have a2 : (insert b (univ.filter (fun u => G.Adj b u ∧ G.Adj x u) ∪ Y x)).card ≤
        (univ.filter (fun u => G.Adj x u)).card := by
      apply card_le_card
      intro u hu
      simp only [mem_insert, mem_union, mem_filter, mem_univ, true_and, Y] at hu ⊢
      rcases hu with rfl | h | h
      exacts [hbx.symm, h.2, h.1]
    rw [card_insert_of_notMem (by simp [Y]), card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro u hu hu'
      simp [Y] at hu hu'; exact hu'.2.2 hu.1)] at a2
    unfold cod
    omega
  rw [card_singleton] at c3
  omega

/-- **Charge inequality.** `C` is the core: a subgraph without bare edges whose support `W`
has core degree at least eight. -/
theorem star_charge (hG : G.CliqueFree 4) (hn : 61 ≤ Fintype.card V)
    (no13 : ∀ U, FreeA G U → U.card ≤ 12)
    (C : SimpleGraph V) (hCb : ∀ x y, C.Adj x y → G.Adj x y ∧ ¬ Bare G x y)
    (hC8 : ∀ x y, C.Adj x y → 8 ≤ (univ.filter (fun u => C.Adj x u)).card)
    (b : V) (L J : Finset V) (hL3 : L.card = 3) (hLJ : L ⊆ J) (hJC : ∀ x ∈ J, C.Adj b x)
    (hJi : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y)
    (E34 : MinE 34 8 129) (E35 : MinE 35 8 140) (R37 : Ram 23 7) (R38 : Ram 29 8)
    (R39 : Ram 36 9) (col : Col8) :
    Fintype.card V + J.card + ∑ x ∈ L, (cod G b x + keep (cod G b x)) ≤
      37 + (univ.filter (fun u => G.Adj b u)).card
        + ∑ x ∈ L, ((univ.filter (fun u => G.Adj x u)).card - 1) := by
  have nb : ∀ v, (univ.filter (fun u => G.Adj v u)).card ≤ 12 := by
    intro v
    refine no13 _ ⟨?_, ?_⟩
    · intro x hx y hy hb
      simp at hx hy; exact hb.2 v hx.symm hy.symm
    · intro x hx y hy z hz h1 h2 h3
      simp at hx hy hz
      exact no_k4 hG hx hy hz h1 h2 h3
  -- keepable sets at the leaves
  have ex : ∀ x, ∃ Ex : Finset V, x ∈ L → Ex.card = keep (cod G b x) ∧
      (∀ y ∈ Ex, C.Adj x y ∧ y ≠ b ∧ ¬ G.Adj b y) ∧ ∀ y ∈ Ex, ∀ z ∈ Ex, ¬ G.Adj y z := by
    intro x
    by_cases hx : x ∈ L
    swap
    · exact ⟨∅, fun h => (hx h).elim⟩
    have hbx := hJC x (hLJ hx)
    set X := univ.filter (fun u => C.Adj x u ∧ u ≠ b ∧ ¬ G.Adj b u) with hX
    have cX : 7 ≤ X.card + cod G b x := by
      have h8 := hC8 x b hbx.symm
      have : (univ.filter (fun u => C.Adj x u)) ⊆
          insert b (X ∪ univ.filter (fun u => G.Adj b u ∧ G.Adj x u)) := by
        intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu
        simp only [mem_insert, mem_union, hX, mem_filter, mem_univ, true_and]
        have := (hCb x u hu).1
        tauto
      have h1 := card_le_card this
      have h2 := card_insert_le b (X ∪ univ.filter (fun u => G.Adj b u ∧ G.Adj x u))
      have h3 := card_union_le X (univ.filter (fun u => G.Adj b u ∧ G.Adj x u))
      unfold cod
      omega
    have mX : ∀ u ∈ X, C.Adj x u ∧ u ≠ b ∧ ¬ G.Adj b u := by
      intro u hu; simpa [hX] using hu
    unfold keep
    split_ifs with h1 h2
    · -- two nonadjacent vertices in a triangle-free set of size at least three
      obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := two_lt_card.1 (show 2 < X.card by omega)
      have tri : ¬ (G.Adj p q ∧ G.Adj p r ∧ G.Adj q r) := fun h =>
        no_k4 hG (hCb _ _ (mX p hp).1).1 (hCb _ _ (mX q hq).1).1 (hCb _ _ (mX r hr).1).1
          h.1 h.2.1 h.2.2
      have mk : ∀ s t, s ∈ X → t ∈ X → s ≠ t → ¬ G.Adj s t →
          ∃ Ex : Finset V, x ∈ L → Ex.card = 2 ∧
          (∀ y ∈ Ex, C.Adj x y ∧ y ≠ b ∧ ¬ G.Adj b y) ∧ ∀ y ∈ Ex, ∀ z ∈ Ex, ¬ G.Adj y z := by
        intro s t hs ht hne hst
        refine ⟨{s, t}, fun _ => ⟨card_pair hne, ?_, ?_⟩⟩
        · intro y hy
          rw [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          exacts [mX _ hs, mX _ ht]
        · intro y hy z hz h
          rw [mem_insert, mem_singleton] at hy hz
          rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
          exacts [h.ne rfl, hst h, hst h.symm, h.ne rfl]
      by_cases a1 : G.Adj p q
      · by_cases a2 : G.Adj p r
        · exact mk q r hq hr hqr fun a3 => tri ⟨a1, a2, a3⟩
        · exact mk p r hp hr hpr a2
      · exact mk p q hp hq hpq a1
    · obtain ⟨p, hp⟩ := card_pos.1 (show 0 < X.card by omega)
      refine ⟨{p}, fun _ => ⟨card_singleton p, ?_, ?_⟩⟩
      · intro y hy; rw [mem_singleton] at hy; subst hy; exact mX _ hp
      · intro y hy z hz h
        rw [mem_singleton] at hy hz; subst hy; subst hz; exact h.ne rfl
    · exact ⟨∅, fun _ => ⟨card_empty, by simp, by simp⟩⟩
  choose E hE using ex
  set W := univ.filter (fun v => ∃ u, C.Adj v u) with hWd
  have hW : ∀ v ∈ W, (univ.filter (fun u => Bare G v u)).card ≤ 4 := by
    intro v hv
    obtain ⟨u, hu⟩ : ∃ u, C.Adj v u := by simpa [hWd] using hv
    have h8 := hC8 v u hu
    have hd : Disjoint (univ.filter (fun u => Bare G v u)) (univ.filter (fun u => C.Adj v u)) := by
      rw [Finset.disjoint_left]; intro t ht ht'
      simp at ht ht'; exact (hCb v t ht').2 ht
    have hs : univ.filter (fun u => Bare G v u) ∪ univ.filter (fun u => C.Adj v u) ⊆
        univ.filter (fun u => G.Adj v u) := by
      intro t ht
      simp only [mem_union, mem_filter, mem_univ, true_and] at ht ⊢
      rcases ht with h | h
      exacts [h.1, (hCb v t h).1]
    have := card_le_card hs
    rw [card_union_of_disjoint hd] at this
    have := nb v
    omega
  have hr := star_residual_le hG hn no13 W hW b L J E hL3 hLJ
    (fun x hx => by simp only [hWd, mem_filter, mem_univ, true_and]; exact ⟨b, (hJC x hx).symm⟩)
    (fun x hx => hCb b x (hJC x hx)) hJi
    (fun x hx y hy => by
      simp only [hWd, mem_filter, mem_univ, true_and]
      exact ⟨x, ((hE x hx).2.1 y hy).1.symm⟩)
    (fun x hx y hy => (hCb x y ((hE x hx).2.1 y hy).1).2)
    (fun x hx => (hE x hx).2.2) E34 E35 R37 R38 R39 col
  have hd := deleted_card G b L J E hLJ (fun x hx => (hCb b x (hJC x hx)).1)
    (fun x hx y hy => ⟨(hCb x y ((hE x hx).2.1 y hy).1).1, ((hE x hx).2.1 y hy).2⟩)
  have hs : ∑ x ∈ L, (cod G b x + (E x).card) = ∑ x ∈ L, (cod G b x + keep (cod G b x)) :=
    sum_congr rfl fun x hx => by rw [(hE x hx).1]
  omega

/-- Consequence at order 63 and above: for an independent list `J` of core neighbours and
three of its members with `s` of them of codegree at least three and `t` at least four. -/
theorem star_score63 (hG : G.CliqueFree 4) (hn : 63 ≤ Fintype.card V)
    (no13 : ∀ U, FreeA G U → U.card ≤ 12)
    (C : SimpleGraph V) (hCb : ∀ x y, C.Adj x y → G.Adj x y ∧ ¬ Bare G x y)
    (hC8 : ∀ x y, C.Adj x y → 8 ≤ (univ.filter (fun u => C.Adj x u)).card)
    (b : V) (L J : Finset V) (hL3 : L.card = 3) (hLJ : L ⊆ J) (hJC : ∀ x ∈ J, C.Adj b x)
    (hJi : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y)
    (w : V → ℕ) (hw : ∀ x ∈ L, w x + 4 ≤ cod G b x + keep (cod G b x) +
      (12 - (univ.filter (fun u => G.Adj x u)).card))
    (E34 : MinE 34 8 129) (E35 : MinE 35 8 140) (R37 : Ram 23 7) (R38 : Ram 29 8)
    (R39 : Ram 36 9) (col : Col8) :
    J.card + (12 - (univ.filter (fun u => G.Adj b u)).card) + ∑ x ∈ L, w x ≤ 7 := by
  have nb : ∀ v, (univ.filter (fun u => G.Adj v u)).card ≤ 12 := by
    intro v
    refine no13 _ ⟨?_, ?_⟩
    · intro x hx y hy hb
      simp at hx hy; exact hb.2 v hx.symm hy.symm
    · intro x hx y hy z hz h1 h2 h3
      simp at hx hy hz
      exact no_k4 hG hx hy hz h1 h2 h3
  have h := star_charge hG (by omega) no13 C hCb hC8 b L J hL3 hLJ hJC hJi E34 E35 R37 R38 R39 col
  have h2 : ∑ x ∈ L, w x + ∑ x ∈ L, ((univ.filter (fun u => G.Adj x u)).card - 1) ≤
      ∑ x ∈ L, (cod G b x + keep (cod G b x)) + ∑ _x ∈ L, 7 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have := hw x hx
    have := nb x
    have : 1 ≤ (univ.filter (fun u => G.Adj x u)).card :=
      card_pos.2 ⟨b, by simp [(hCb b x (hJC x (hLJ hx))).1.symm]⟩
    omega
  rw [sum_const, hL3, smul_eq_mul] at h2
  have := nb b
  omega

/- ## Core links -/

/-- `r` restricted to `N` becomes bipartite after removal of at most one edge. -/
def Near {V : Type} (N : Finset V) (r : V → V → Prop) : Prop :=
  ∃ (side : V → Prop) (p q : V), ∀ x ∈ N, ∀ y ∈ N, r x y → (side x ↔ side y) →
    (x = p ∧ y = q) ∨ (x = q ∧ y = p)

/-- A near-bipartite link lets a good colouring extend over its centre. -/
theorem near_extend {V : Type} [Fintype V] (C : SimpleGraph V) (v : V) (N : Finset V)
    (hN : ∀ x, C.Adj v x → x ∈ N) (hnear : Near N C.Adj)
    (K : SimpleGraph V) (hK : ∀ x y z, x ≠ v → y ≠ v → z ≠ v →
      C.Adj x y → C.Adj x z → C.Adj y z → T K x y z) : ∃ K', Good C K' := by
  obtain ⟨side, p, q, hs⟩ := hnear
  -- orient the spokes so that the exceptional edge is compatible
  let sp : V → Prop := fun x => if (side p ↔ K.Adj p q) then ¬ side x else side x
  have hsp : ∀ x ∈ N, ∀ y ∈ N, C.Adj x y → ¬ (sp x ↔ sp y) ∨
      ((sp x ↔ sp y) ∧ (K.Adj x y ↔ ¬ sp x)) := by
    intro x hx y hy hxy
    by_cases h : (side x ↔ side y)
    · right
      rcases hs x hx y hy hxy h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [sp]; split_ifs <;> tauto
      · rw [K.adj_comm]; simp only [sp]; split_ifs <;> tauto
    · left; simp only [sp]; split_ifs <;> tauto
  let K' : SimpleGraph V :=
    { Adj := fun a b => a ≠ b ∧ if a = v then sp b else if b = v then sp a else K.Adj a b
      symm := ⟨by
        rintro a b ⟨h, h'⟩
        refine ⟨h.symm, ?_⟩
        by_cases ha : a = v
        · subst ha; simpa [h.symm] using h'
        · by_cases hb : b = v
          · subst hb; simpa [ha] using h'
          · simp only [ha, hb, if_false] at h' ⊢; exact h'.symm⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  have keepK : ∀ a b, a ≠ v → b ≠ v → (K'.Adj a b ↔ K.Adj a b) := by
    intro a b ha hb
    simp only [K', ha, hb, if_false]
    exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
  have spoke : ∀ a, C.Adj v a → (K'.Adj v a ↔ sp a) := by
    intro a ha; simp [K', ha.ne]
  have aux : ∀ {p q a b c k : Prop}, (¬ (p ↔ q) ∨ ((p ↔ q) ∧ (k ↔ ¬ p))) → (a ↔ p) →
      (b ↔ q) → (c ↔ k) → ¬ (a ∧ b ∧ c) ∧ (a ∨ b ∨ c) := by
    intro p q a b c k; tauto
  have thru : ∀ b c, C.Adj v b → C.Adj v c → C.Adj b c → T K' v b c := by
    intro b c hb hc hbc
    exact aux (hsp b (hN b hb) c (hN c hc) hbc) (spoke b hb) (spoke c hc)
      (keepK b c hb.ne' hc.ne')
  refine ⟨K', ?_⟩
  intro a b c hab hac hbc
  by_cases ha : a = v
  · subst ha; exact thru b c hab hac hbc
  by_cases hb : b = v
  · subst hb; exact (thru a c hab.symm hbc hac).s12
  by_cases hc : c = v
  · subst hc; exact (thru a b hac.symm hbc.symm hab).s12.s23
  rw [keepK _ _ ha hb, keepK _ _ ha hc, keepK _ _ hb hc]
  exact hK a b c ha hb hc hab hac hbc

/-- In a triangle-free link of order at most eight that is not near-bipartite, a vertex of
degree `h ≥ 4` has at least `2 (h - 3)` neighbours of degree two. -/
theorem link8 {V : Type} (N : Finset V) (r : V → V → Prop) (sym : ∀ x y, r x y → r y x)
    (tf : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, r x y → r x z → r y z → False)
    (irr : ∀ x, ¬ r x x) (d : V → ℕ)
    (hd : ∀ x ∈ N, d x = (N.filter (fun y => r x y)).card) (h2 : ∀ x ∈ N, 2 ≤ d x)
    (hN : N.card ≤ 8) (hnot : ¬ Near N r) (u : V) (hu : u ∈ N) (h4 : 4 ≤ d u) :
    2 * (d u - 3) ≤ (N.filter (fun y => r u y ∧ d y = 2)).card := by
  set J := N.filter (fun y => r u y) with hJ
  set O := (N \ J).erase u with hO
  have uJ : u ∉ J := by simp [hJ, irr]
  have cO : O.card + d u + 1 = N.card := by
    have h1 := card_sdiff_add_card_eq_card (filter_subset (fun y => r u y) N)
    have h3 : u ∈ N \ J := mem_sdiff.2 ⟨hu, uJ⟩
    have h5 := card_erase_add_one h3
    have h6 := hd u hu
    rw [← hJ] at h1 h6
    rw [← hO] at h5
    omega
  have Jind : ∀ x ∈ J, ∀ y ∈ J, ¬ r x y := by
    intro x hx y hy h
    rw [hJ, mem_filter] at hx hy
    exact tf u hu x hx.1 y hy.1 hx.2 hy.2 h
  have split : ∀ x ∈ N, x ∈ J ∨ x = u ∨ x ∈ O := by
    intro x hx
    by_cases a : x ∈ J
    · exact Or.inl a
    by_cases b : x = u
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (by simp [hO, hx, a, b]))
  have uO : ∀ x ∈ O, ¬ r u x := by
    intro x hx h
    simp only [hO, mem_erase, mem_sdiff] at hx
    exact hx.2.2 (by simp [hJ, hx.2.1, h])
  have ON : ∀ x ∈ O, x ∈ N := fun x hx => by
    simp only [hO, mem_erase, mem_sdiff] at hx; exact hx.2.1
  have OJ : ∀ x ∈ O, x ∉ J := fun x hx => by
    simp only [hO, mem_erase, mem_sdiff] at hx; exact hx.2.2
  -- two distinct edges inside `O`
  have edges : ∀ p q : V, ∃ x ∈ O, ∃ y ∈ O, r x y ∧
      ¬ ((x = p ∧ y = q) ∨ (x = q ∧ y = p)) := by
    intro p q
    by_contra hcon
    push Not at hcon
    apply hnot
    refine ⟨fun x => x ∈ J, p, q, ?_⟩
    intro x hx y hy hxy hiff
    by_contra hne
    rcases split x hx with h | rfl | h
    · exact Jind x h y (hiff.1 h) hxy
    · exact uJ (hiff.2 (by simp [hJ, hy, hxy]))
    · rcases split y hy with h' | rfl | h'
      · exact OJ x h (hiff.2 h')
      · exact uO x h (sym _ _ hxy)
      · have := hcon x h y h' hxy
        tauto
  obtain ⟨p, hp, q, hq, hpq, _⟩ := edges u u
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := edges p q
  -- the two edges share a vertex, since `O` has at most three elements
  have cO3 : O.card ≤ 3 := by omega
  have npq : p ≠ q := fun h => irr p (by rw [h] at hpq ⊢; exact hpq)
  -- find a path `a - m - c` in `O`
  have path : ∃ m ∈ O, ∃ a ∈ O, ∃ c ∈ O, a ≠ c ∧ r m a ∧ r m c := by
    by_cases e1 : x = p
    · subst e1
      exact ⟨x, hx, q, hq, y, hy, fun h => hne (Or.inl ⟨rfl, h.symm⟩), hpq, hxy⟩
    by_cases e2 : x = q
    · subst e2
      exact ⟨x, hx, p, hp, y, hy, fun h => hne (Or.inr ⟨rfl, h.symm⟩), sym _ _ hpq, hxy⟩
    by_cases e3 : y = p
    · subst e3
      exact ⟨y, hy, q, hq, x, hx, fun h => e2 h.symm, hpq, sym _ _ hxy⟩
    by_cases e4 : y = q
    · subst e4
      exact ⟨y, hy, p, hp, x, hx, fun h => e1 h.symm, sym _ _ hpq, sym _ _ hxy⟩
    exfalso
    have nxy : x ≠ y := fun h => irr x (by rw [← h] at hxy; exact hxy)
    have hsub : ({p, q, x, y} : Finset V) ⊆ O := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    have : ({p, q, x, y} : Finset V).card = 4 := by
      rw [card_insert_of_notMem (by simp [npq, Ne.symm e1, Ne.symm e3]),
        card_insert_of_notMem (by simp [Ne.symm e2, Ne.symm e4]),
        card_insert_of_notMem (by simp [nxy]), card_singleton]
    have := card_le_card hsub
    omega
  obtain ⟨m, hm, a, ha, c, hc, hac, hma, hmc⟩ := path
  have nma : m ≠ a := fun h => irr a (by rw [h] at hma; exact hma)
  have nmc : m ≠ c := fun h => irr c (by rw [h] at hmc; exact hmc)
  have c3 : ({m, a, c} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [nma, nmc]), card_pair hac]
  have hsub : ({m, a, c} : Finset V) ⊆ O := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have Oeq : O = {m, a, c} := (eq_of_subset_of_card_le hsub (by omega)).symm
  have hdu : d u = 4 := by have := card_le_card hsub; omega
  have nac : ¬ r a c := fun h => tf m (ON m hm) a (ON a ha) c (ON c hc) hma hmc h
  -- neighbours of `u` adjacent to `m` have degree two
  have deg2 : ∀ z ∈ J, r z m → d z = 2 := by
    intro z hz hzm
    have hzN : z ∈ N := (mem_filter.1 hz).1
    have huz : r u z := (mem_filter.1 hz).2
    have : N.filter (fun y => r z y) ⊆ {u, m} := by
      intro t ht
      rw [mem_filter] at ht
      rcases split t ht.1 with h | rfl | h
      · exact (Jind z hz t h ht.2).elim
      · simp
      · rw [Oeq] at h
        simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl | rfl
        · simp
        · exact (tf z hzN m (ON m hm) t ht.1 hzm ht.2 hma).elim
        · exact (tf z hzN m (ON m hm) t ht.1 hzm ht.2 hmc).elim
    have h3 := card_le_card this
    rw [← hd z hzN] at h3
    have := h2 z hzN
    have := card_le_two (a := u) (b := m)
    omega
  -- at least two of them
  have two : ∃ z ∈ J, ∃ z' ∈ J, z ≠ z' ∧ r z m ∧ r z' m := by
    by_contra hcon
    push Not at hcon
    apply hnot
    -- at most one neighbour of `u` is adjacent to `m`; call it `z0`
    have hz0 : ∃ z0, ∀ z ∈ J, r z m → z = z0 := by
      by_cases h : ∃ z ∈ J, r z m
      · obtain ⟨z0, h0, h0m⟩ := h
        exact ⟨z0, fun z hz hzm => by_contra fun hne => hcon z hz z0 h0 hne hzm h0m⟩
      · push Not at h
        exact ⟨u, fun z hz hzm => (h z hz hzm).elim⟩
    obtain ⟨z0, hz0⟩ := hz0
    refine ⟨fun x => x ∈ J ∨ x = m, z0, m, ?_⟩
    have other : ∀ x ∈ N, ¬ (x ∈ J ∨ x = m) → x = u ∨ x = a ∨ x = c := by
      intro x hx h
      rcases split x hx with h' | h' | h'
      · exact (h (Or.inl h')).elim
      · exact Or.inl h'
      · rw [Oeq] at h'
        simp only [mem_insert, mem_singleton] at h'
        rcases h' with h' | h' | h'
        · exact (h (Or.inr h')).elim
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
    intro x hx y hy hxy hiff
    by_cases h : x ∈ J ∨ x = m
    · rcases h with hxJ | rfl
      · rcases hiff.1 (Or.inl hxJ) with hyJ | rfl
        · exact (Jind x hxJ y hyJ hxy).elim
        · exact Or.inl ⟨hz0 x hxJ hxy, rfl⟩
      · rcases hiff.1 (Or.inr rfl) with hyJ | rfl
        · exact Or.inr ⟨rfl, hz0 y hyJ (sym _ _ hxy)⟩
        · exact (irr _ hxy).elim
    · exfalso
      have h' : ¬ (y ∈ J ∨ y = m) := fun k => h (hiff.2 k)
      have ox := other x hx h
      have oy := other y hy h'
      have hua := uO a ha
      have huc := uO c hc
      clear * - ox oy hua huc nac irr sym hxy
      rcases ox with rfl | rfl | rfl <;> rcases oy with rfl | rfl | rfl
      · exact irr _ hxy
      · exact hua hxy
      · exact huc hxy
      · exact hua (sym _ _ hxy)
      · exact irr _ hxy
      · exact nac hxy
      · exact huc (sym _ _ hxy)
      · exact nac (sym _ _ hxy)
      · exact irr _ hxy
  obtain ⟨z, hz, z', hz', hne', hzm, hzm'⟩ := two
  have hsub2 : ({z, z'} : Finset V) ⊆ N.filter (fun y => r u y ∧ d y = 2) := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · have := mem_filter.1 hz; exact mem_filter.2 ⟨this.1, this.2, deg2 _ hz hzm⟩
    · have := mem_filter.1 hz'; exact mem_filter.2 ⟨this.1, this.2, deg2 _ hz' hzm'⟩
  have := card_le_card hsub2
  rw [card_pair hne'] at this
  omega

/-- At least three vertices lie outside the closed neighbourhood. -/
theorem link_small {V : Type} (N : Finset V) (r : V → V → Prop) (sym : ∀ x y, r x y → r y x)
    (tf : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, r x y → r x z → r y z → False)
    (irr : ∀ x, ¬ r x x)
    (hnot : ¬ Near N r) (u : V) (hu : u ∈ N) :
    (N.filter (fun y => r u y)).card + 4 ≤ N.card := by
  by_contra! hcon4
  set d : V → ℕ := fun x => (N.filter (fun y => r x y)).card with hdd
  have hd : ∀ x ∈ N, d x = (N.filter (fun y => r x y)).card := fun _ _ => rfl
  change N.card < d u + 4 at hcon4
  set J := N.filter (fun y => r u y) with hJ
  set O := (N \ J).erase u with hO
  have uJ : u ∉ J := by simp [hJ, irr]
  have cO : O.card + d u + 1 = N.card := by
    have h1 := card_sdiff_add_card_eq_card (filter_subset (fun y => r u y) N)
    have h3 : u ∈ N \ J := mem_sdiff.2 ⟨hu, uJ⟩
    have h5 := card_erase_add_one h3
    have h6 := hd u hu
    rw [← hJ] at h1 h6
    rw [← hO] at h5
    omega
  have Jind : ∀ x ∈ J, ∀ y ∈ J, ¬ r x y := by
    intro x hx y hy h
    rw [hJ, mem_filter] at hx hy
    exact tf u hu x hx.1 y hy.1 hx.2 hy.2 h
  have split : ∀ x ∈ N, x ∈ J ∨ x = u ∨ x ∈ O := by
    intro x hx
    by_cases a : x ∈ J
    · exact Or.inl a
    by_cases b : x = u
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (by simp [hO, hx, a, b]))
  have uO : ∀ x ∈ O, ¬ r u x := by
    intro x hx h
    simp only [hO, mem_erase, mem_sdiff] at hx
    exact hx.2.2 (by simp [hJ, hx.2.1, h])
  have ON : ∀ x ∈ O, x ∈ N := fun x hx => by
    simp only [hO, mem_erase, mem_sdiff] at hx; exact hx.2.1
  have OJ : ∀ x ∈ O, x ∉ J := fun x hx => by
    simp only [hO, mem_erase, mem_sdiff] at hx; exact hx.2.2
  -- two distinct edges inside `O`
  have edges : ∀ p q : V, ∃ x ∈ O, ∃ y ∈ O, r x y ∧
      ¬ ((x = p ∧ y = q) ∨ (x = q ∧ y = p)) := by
    intro p q
    by_contra hcon
    push Not at hcon
    apply hnot
    refine ⟨fun x => x ∈ J, p, q, ?_⟩
    intro x hx y hy hxy hiff
    by_contra hne
    rcases split x hx with h | rfl | h
    · exact Jind x h y (hiff.1 h) hxy
    · exact uJ (hiff.2 (by simp [hJ, hy, hxy]))
    · rcases split y hy with h' | rfl | h'
      · exact OJ x h (hiff.2 h')
      · exact uO x h (sym _ _ hxy)
      · have := hcon x h y h' hxy
        tauto
  obtain ⟨p, hp, q, hq, hpq, _⟩ := edges u u
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := edges p q
  -- the two edges share a vertex, since `O` has at most three elements
  have cO3 : O.card ≤ 3 := by omega
  have npq : p ≠ q := fun h => irr p (by rw [h] at hpq ⊢; exact hpq)
  -- find a path `a - m - c` in `O`
  have path : ∃ m ∈ O, ∃ a ∈ O, ∃ c ∈ O, a ≠ c ∧ r m a ∧ r m c := by
    by_cases e1 : x = p
    · subst e1
      exact ⟨x, hx, q, hq, y, hy, fun h => hne (Or.inl ⟨rfl, h.symm⟩), hpq, hxy⟩
    by_cases e2 : x = q
    · subst e2
      exact ⟨x, hx, p, hp, y, hy, fun h => hne (Or.inr ⟨rfl, h.symm⟩), sym _ _ hpq, hxy⟩
    by_cases e3 : y = p
    · subst e3
      exact ⟨y, hy, q, hq, x, hx, fun h => e2 h.symm, hpq, sym _ _ hxy⟩
    by_cases e4 : y = q
    · subst e4
      exact ⟨y, hy, p, hp, x, hx, fun h => e1 h.symm, sym _ _ hpq, sym _ _ hxy⟩
    exfalso
    have nxy : x ≠ y := fun h => irr x (by rw [← h] at hxy; exact hxy)
    have hsub : ({p, q, x, y} : Finset V) ⊆ O := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    have : ({p, q, x, y} : Finset V).card = 4 := by
      rw [card_insert_of_notMem (by simp [npq, Ne.symm e1, Ne.symm e3]),
        card_insert_of_notMem (by simp [Ne.symm e2, Ne.symm e4]),
        card_insert_of_notMem (by simp [nxy]), card_singleton]
    have := card_le_card hsub
    omega
  obtain ⟨m, hm, a, ha, c, hc, hac, hma, hmc⟩ := path
  have nma : m ≠ a := fun h => irr a (by rw [h] at hma; exact hma)
  have nmc : m ≠ c := fun h => irr c (by rw [h] at hmc; exact hmc)
  have c3 : ({m, a, c} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [nma, nmc]), card_pair hac]
  have hsub : ({m, a, c} : Finset V) ⊆ O := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have := card_le_card hsub
  omega

/-- If at most three vertices lie outside the closed neighbourhood of `u` in a triangle-free
graph that is not near-bipartite, then some vertex has degree at least four. -/
theorem link7 {V : Type} (N : Finset V) (r : V → V → Prop) (sym : ∀ x y, r x y → r y x)
    (tf : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, r x y → r x z → r y z → False)
    (irr : ∀ x, ¬ r x x) (d : V → ℕ)
    (hd : ∀ x ∈ N, d x = (N.filter (fun y => r x y)).card)
    (hnot : ¬ Near N r) (u : V) (hu : u ∈ N) (h4 : N.card ≤ d u + 4) :
    ∃ m ∈ N, 4 ≤ d m := by
  set J := N.filter (fun y => r u y) with hJ
  set O := (N \ J).erase u with hO
  have uJ : u ∉ J := by simp [hJ, irr]
  have cO : O.card + d u + 1 = N.card := by
    have h1 := card_sdiff_add_card_eq_card (filter_subset (fun y => r u y) N)
    have h3 : u ∈ N \ J := mem_sdiff.2 ⟨hu, uJ⟩
    have h5 := card_erase_add_one h3
    have h6 := hd u hu
    rw [← hJ] at h1 h6
    rw [← hO] at h5
    omega
  have Jind : ∀ x ∈ J, ∀ y ∈ J, ¬ r x y := by
    intro x hx y hy h
    rw [hJ, mem_filter] at hx hy
    exact tf u hu x hx.1 y hy.1 hx.2 hy.2 h
  have split : ∀ x ∈ N, x ∈ J ∨ x = u ∨ x ∈ O := by
    intro x hx
    by_cases a : x ∈ J
    · exact Or.inl a
    by_cases b : x = u
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (by simp [hO, hx, a, b]))
  have uO : ∀ x ∈ O, ¬ r u x := by
    intro x hx h
    simp only [hO, mem_erase, mem_sdiff] at hx
    exact hx.2.2 (by simp [hJ, hx.2.1, h])
  have ON : ∀ x ∈ O, x ∈ N := fun x hx => by
    simp only [hO, mem_erase, mem_sdiff] at hx; exact hx.2.1
  have OJ : ∀ x ∈ O, x ∉ J := fun x hx => by
    simp only [hO, mem_erase, mem_sdiff] at hx; exact hx.2.2
  -- two distinct edges inside `O`
  have edges : ∀ p q : V, ∃ x ∈ O, ∃ y ∈ O, r x y ∧
      ¬ ((x = p ∧ y = q) ∨ (x = q ∧ y = p)) := by
    intro p q
    by_contra hcon
    push Not at hcon
    apply hnot
    refine ⟨fun x => x ∈ J, p, q, ?_⟩
    intro x hx y hy hxy hiff
    by_contra hne
    rcases split x hx with h | rfl | h
    · exact Jind x h y (hiff.1 h) hxy
    · exact uJ (hiff.2 (by simp [hJ, hy, hxy]))
    · rcases split y hy with h' | rfl | h'
      · exact OJ x h (hiff.2 h')
      · exact uO x h (sym _ _ hxy)
      · have := hcon x h y h' hxy
        tauto
  obtain ⟨p, hp, q, hq, hpq, _⟩ := edges u u
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := edges p q
  -- the two edges share a vertex, since `O` has at most three elements
  have cO3 : O.card ≤ 3 := by omega
  have npq : p ≠ q := fun h => irr p (by rw [h] at hpq ⊢; exact hpq)
  -- find a path `a - m - c` in `O`
  have path : ∃ m ∈ O, ∃ a ∈ O, ∃ c ∈ O, a ≠ c ∧ r m a ∧ r m c := by
    by_cases e1 : x = p
    · subst e1
      exact ⟨x, hx, q, hq, y, hy, fun h => hne (Or.inl ⟨rfl, h.symm⟩), hpq, hxy⟩
    by_cases e2 : x = q
    · subst e2
      exact ⟨x, hx, p, hp, y, hy, fun h => hne (Or.inr ⟨rfl, h.symm⟩), sym _ _ hpq, hxy⟩
    by_cases e3 : y = p
    · subst e3
      exact ⟨y, hy, q, hq, x, hx, fun h => e2 h.symm, hpq, sym _ _ hxy⟩
    by_cases e4 : y = q
    · subst e4
      exact ⟨y, hy, p, hp, x, hx, fun h => e1 h.symm, sym _ _ hpq, sym _ _ hxy⟩
    exfalso
    have nxy : x ≠ y := fun h => irr x (by rw [← h] at hxy; exact hxy)
    have hsub : ({p, q, x, y} : Finset V) ⊆ O := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    have : ({p, q, x, y} : Finset V).card = 4 := by
      rw [card_insert_of_notMem (by simp [npq, Ne.symm e1, Ne.symm e3]),
        card_insert_of_notMem (by simp [Ne.symm e2, Ne.symm e4]),
        card_insert_of_notMem (by simp [nxy]), card_singleton]
    have := card_le_card hsub
    omega
  obtain ⟨m, hm, a, ha, c, hc, hac, hma, hmc⟩ := path
  have nma : m ≠ a := fun h => irr a (by rw [h] at hma; exact hma)
  have nmc : m ≠ c := fun h => irr c (by rw [h] at hmc; exact hmc)
  have c3 : ({m, a, c} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [nma, nmc]), card_pair hac]
  have hsub : ({m, a, c} : Finset V) ⊆ O := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have Oeq : O = {m, a, c} := (eq_of_subset_of_card_le hsub (by omega)).symm
  have nac : ¬ r a c := fun h => tf m (ON m hm) a (ON a ha) c (ON c hc) hma hmc h
  -- at least two of them
  have two : ∃ z ∈ J, ∃ z' ∈ J, z ≠ z' ∧ r z m ∧ r z' m := by
    by_contra hcon
    push Not at hcon
    apply hnot
    -- at most one neighbour of `u` is adjacent to `m`; call it `z0`
    have hz0 : ∃ z0, ∀ z ∈ J, r z m → z = z0 := by
      by_cases h : ∃ z ∈ J, r z m
      · obtain ⟨z0, h0, h0m⟩ := h
        exact ⟨z0, fun z hz hzm => by_contra fun hne => hcon z hz z0 h0 hne hzm h0m⟩
      · push Not at h
        exact ⟨u, fun z hz hzm => (h z hz hzm).elim⟩
    obtain ⟨z0, hz0⟩ := hz0
    refine ⟨fun x => x ∈ J ∨ x = m, z0, m, ?_⟩
    have other : ∀ x ∈ N, ¬ (x ∈ J ∨ x = m) → x = u ∨ x = a ∨ x = c := by
      intro x hx h
      rcases split x hx with h' | h' | h'
      · exact (h (Or.inl h')).elim
      · exact Or.inl h'
      · rw [Oeq] at h'
        simp only [mem_insert, mem_singleton] at h'
        rcases h' with h' | h' | h'
        · exact (h (Or.inr h')).elim
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
    intro x hx y hy hxy hiff
    by_cases h : x ∈ J ∨ x = m
    · rcases h with hxJ | rfl
      · rcases hiff.1 (Or.inl hxJ) with hyJ | rfl
        · exact (Jind x hxJ y hyJ hxy).elim
        · exact Or.inl ⟨hz0 x hxJ hxy, rfl⟩
      · rcases hiff.1 (Or.inr rfl) with hyJ | rfl
        · exact Or.inr ⟨rfl, hz0 y hyJ (sym _ _ hxy)⟩
        · exact (irr _ hxy).elim
    · exfalso
      have h' : ¬ (y ∈ J ∨ y = m) := fun k => h (hiff.2 k)
      have ox := other x hx h
      have oy := other y hy h'
      have hua := uO a ha
      have huc := uO c hc
      clear * - ox oy hua huc nac irr sym hxy
      rcases ox with rfl | rfl | rfl <;> rcases oy with rfl | rfl | rfl
      · exact irr _ hxy
      · exact hua hxy
      · exact huc hxy
      · exact hua (sym _ _ hxy)
      · exact irr _ hxy
      · exact nac hxy
      · exact huc (sym _ _ hxy)
      · exact nac (sym _ _ hxy)
      · exact irr _ hxy
  obtain ⟨z, hz, z', hz', hne', hzm, hzm'⟩ := two
  have zN := fun z (hz : z ∈ J) => (mem_filter.1 hz).1
  have hsub2 : ({a, c, z, z'} : Finset V) ⊆ N.filter (fun y => r m y) := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rw [mem_filter]
    rcases ht with rfl | rfl | rfl | rfl
    exacts [⟨ON _ ha, hma⟩, ⟨ON _ hc, hmc⟩, ⟨zN _ hz, sym _ _ hzm⟩, ⟨zN _ hz', sym _ _ hzm'⟩]
  have nJ : ∀ x ∈ O, ∀ y ∈ J, x ≠ y := fun x hx y hy h => OJ x hx (h ▸ hy)
  refine ⟨m, ON m hm, ?_⟩
  have := card_le_card hsub2
  rw [card_insert_of_notMem (by simp [hac, nJ a ha z hz, nJ a ha z' hz']),
    card_insert_of_notMem (by simp [nJ c hc z hz, nJ c hc z' hz']), card_pair hne'] at this
  rw [hd m (ON m hm)]; omega

set_option maxHeartbeats 2000000 in
/-- A triangle-free graph with all degrees two on at most seven vertices is near-bipartite. -/
lemma two_regular_near {V : Type} (N : Finset V) (r : V → V → Prop) (sym : ∀ x y, r x y → r y x)
    (tf : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, r x y → r x z → r y z → False)
    (irr : ∀ x, ¬ r x x) (hd : ∀ x ∈ N, (N.filter (fun y => r x y)).card = 2)
    (hN : N.card ≤ 7) (u : V) (hu : u ∈ N) : Near N r := by
  -- the second neighbour
  have other : ∀ x ∈ N, ∀ y ∈ N, r x y → ∃ z ∈ N, z ≠ y ∧ r x z ∧
      ∀ w ∈ N, r x w → w = y ∨ w = z := by
    intro x hx y hy hxy
    obtain ⟨s, t, hst, he⟩ := card_eq_two.1 (hd x hx)
    have hm : ∀ w, w ∈ N ∧ r x w ↔ w = s ∨ w = t := by
      intro w
      have : w ∈ N.filter (fun y => r x y) ↔ w ∈ ({s, t} : Finset V) := by rw [he]
      simpa using this
    have hs := (hm s).2 (Or.inl rfl)
    have ht := (hm t).2 (Or.inr rfl)
    rcases (hm y).1 ⟨hy, hxy⟩ with rfl | rfl
    · exact ⟨t, ht.1, hst.symm, ht.2, fun w hw h => (hm w).1 ⟨hw, h⟩⟩
    · exact ⟨s, hs.1, hst, hs.2, fun w hw h => ((hm w).1 ⟨hw, h⟩).symm⟩
  obtain ⟨p, hp⟩ := card_pos.1 (show 0 < (N.filter (fun y => r u y)).card by rw [hd u hu]; omega)
  rw [mem_filter] at hp
  obtain ⟨hp, hup⟩ := hp
  obtain ⟨q, hq, hqp, huq, nu⟩ := other u hu p hp hup
  obtain ⟨p', hp', hp'u, hpp', np⟩ := other p hp u hu (sym _ _ hup)
  obtain ⟨q', hq', hq'u, hqq', nq⟩ := other q hq u hu (sym _ _ huq)
  have npq : ¬ r p q := fun h => tf u hu p hp q hq hup huq h
  have e1 : p' ≠ p := fun h => irr p (by rw [h] at hpp'; exact hpp')
  have e2 : p' ≠ q := fun h => npq (by rw [h] at hpp'; exact hpp')
  have e3 : q' ≠ q := fun h => irr q (by rw [h] at hqq'; exact hqq')
  have e4 : q' ≠ p := fun h => npq (sym _ _ (by rw [h] at hqq'; exact hqq'))
  have eup : u ≠ p := fun h => irr p (by rw [h] at hup; exact hup)
  have euq : u ≠ q := fun h => irr q (by rw [h] at huq; exact huq)
  have nup' : ¬ r u p' := fun h => tf p hp u hu p' hp' (sym _ _ hup) hpp' h
  have nuq' : ¬ r u q' := fun h => tf q hq u hu q' hq' (sym _ _ huq) hqq' h
  -- an edge inside the first side lies in the rest
  have rest : ∀ x ∈ N, ∀ y ∈ N, r x y → (x ≠ u ∧ x ≠ p' ∧ x ≠ q') → (y ≠ u ∧ y ≠ p' ∧ y ≠ q') →
      x ≠ p ∧ x ≠ q := by
    intro x _ y hy hxy _ h2
    constructor
    · rintro rfl; rcases np y hy hxy with h | h; exacts [h2.1 h, h2.2.1 h]
    · rintro rfl; rcases nq y hy hxy with h | h; exacts [h2.1 h, h2.2.2 h]
  have eight : ∀ l : List V, l.Nodup → l.length = 8 → (∀ x ∈ l, x ∈ N) → False := by
    intro l hn hl hm
    have := card_le_card (show l.toFinset ⊆ N from fun x hx => hm x (by simpa using hx))
    rw [List.toFinset_card_of_nodup hn, hl] at this
    omega
  refine Classical.byContradiction fun hnot => ?_
  -- two different edges on the same sides
  have bad : ∀ a b : V, ∃ x ∈ N, ∃ y ∈ N, r x y ∧
      ((x ≠ u ∧ x ≠ p' ∧ x ≠ q') ↔ (y ≠ u ∧ y ≠ p' ∧ y ≠ q')) ∧
      ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
    intro a b
    by_contra hcon
    push Not at hcon
    exact hnot ⟨fun x => x ≠ u ∧ x ≠ p' ∧ x ≠ q', a, b, fun x hx y hy hxy hs => by
      have := hcon x hx y hy hxy hs; tauto⟩
  have nou : ∀ x ∈ N, r u x → x ≠ u ∧ x ≠ p' ∧ x ≠ q' := by
    intro x hx h
    rcases nu x hx h with rfl | rfl
    · exact ⟨eup.symm, e1.symm, e4.symm⟩
    · exact ⟨euq.symm, e2.symm, e3.symm⟩
  by_cases hpq' : r p' q'
  · obtain ⟨x, hx, y, hy, hxy, hs, hne⟩ := bad p' q'
    have npp : p' ≠ q' := fun h => irr q' (by rw [h] at hpq'; exact hpq')
    by_cases hx1 : x ≠ u ∧ x ≠ p' ∧ x ≠ q'
    · have hy1 := hs.1 hx1
      have hx2 := rest x hx y hy hxy hx1 hy1
      have hy2 := rest y hy x hx (sym _ _ hxy) hy1 hx1
      obtain ⟨z, hz, hzy, hxz, _⟩ := other x hx y hy hxy
      obtain ⟨t, _, _, _, nt⟩ := other p' hp' p hp (sym _ _ hpp')
      obtain ⟨t', _, _, _, nt'⟩ := other q' hq' q hq (sym _ _ hqq')
      have ht : q' = t := by rcases nt q' hq' hpq' with h | h; exacts [(e4 h).elim, h]
      have ht' : p' = t' := by
        rcases nt' p' hp' (sym _ _ hpq') with h | h; exacts [(e2 h).elim, h]
      have hz1 : z ≠ u ∧ z ≠ p' ∧ z ≠ q' ∧ z ≠ p ∧ z ≠ q ∧ z ≠ x := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
        · rcases nu x hx (sym _ _ hxz) with h | h; exacts [hx2.1 h, hx2.2 h]
        · rcases nt x hx (sym _ _ hxz) with h | h
          exacts [hx2.1 h, hx1.2.2 (h.trans ht.symm)]
        · rcases nt' x hx (sym _ _ hxz) with h | h
          exacts [hx2.2 h, hx1.2.1 (h.trans ht'.symm)]
        · rcases np x hx (sym _ _ hxz) with h | h; exacts [hx1.1 h, hx1.2.1 h]
        · rcases nq x hx (sym _ _ hxz) with h | h; exacts [hx1.1 h, hx1.2.2 h]
        · exact irr _ hxz
      have hxyne : x ≠ y := fun h => irr y (by rw [h] at hxy; exact hxy)
      obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hz1
      obtain ⟨x1, x2, x3⟩ := hx1
      obtain ⟨y1, y2, y3⟩ := hy1
      obtain ⟨x4, x5⟩ := hx2
      obtain ⟨y4, y5⟩ := hy2
      refine eight [u, p, q, p', q', x, y, z] ?_ rfl ?_
      · simp [eup, euq, hp'u.symm, hq'u.symm, hqp.symm, e1.symm, e2.symm, e3.symm, e4.symm, npp,
          x1.symm, x2.symm, x3.symm, x4.symm, x5.symm, y1.symm, y2.symm, y3.symm, y4.symm,
          y5.symm, z1.symm, z2.symm, z3.symm, z4.symm, z5.symm, z6.symm, hxyne, hzy.symm]
      · simp [hu, hp, hq, hp', hq', hx, hy, hz]
    · have hy1 : ¬ (y ≠ u ∧ y ≠ p' ∧ y ≠ q') := fun h => hx1 (hs.2 h)
      have hxu : x ≠ u := by rintro rfl; exact hy1 (nou y hy hxy)
      have hyu : y ≠ u := by rintro rfl; exact hx1 (nou x hx (sym _ _ hxy))
      have hx3 : x = p' ∨ x = q' := by
        by_contra h; push Not at h; exact hx1 ⟨hxu, h⟩
      have hy3 : y = p' ∨ y = q' := by
        by_contra h; push Not at h; exact hy1 ⟨hyu, h⟩
      rcases hx3 with rfl | rfl <;> rcases hy3 with rfl | rfl
      exacts [irr _ hxy, hne (Or.inl ⟨rfl, rfl⟩), hne (Or.inr ⟨rfl, rfl⟩), irr _ hxy]
  · -- every bad edge is in the rest
    have inRest : ∀ x ∈ N, ∀ y ∈ N, r x y →
        ((x ≠ u ∧ x ≠ p' ∧ x ≠ q') ↔ (y ≠ u ∧ y ≠ p' ∧ y ≠ q')) →
        (x ≠ u ∧ x ≠ p' ∧ x ≠ q') ∧ (y ≠ u ∧ y ≠ p' ∧ y ≠ q') ∧ (x ≠ p ∧ x ≠ q) ∧
        (y ≠ p ∧ y ≠ q) := by
      intro x hx y hy hxy hs
      by_cases hx1 : x ≠ u ∧ x ≠ p' ∧ x ≠ q'
      · have hy1 := hs.1 hx1
        exact ⟨hx1, hy1, rest x hx y hy hxy hx1 hy1, rest y hy x hx (sym _ _ hxy) hy1 hx1⟩
      · exfalso
        have hy1 : ¬ (y ≠ u ∧ y ≠ p' ∧ y ≠ q') := fun h => hx1 (hs.2 h)
        have hxu : x ≠ u := by rintro rfl; exact hy1 (nou y hy hxy)
        have hyu : y ≠ u := by rintro rfl; exact hx1 (nou x hx (sym _ _ hxy))
        have hx3 : x = p' ∨ x = q' := by
          by_contra h; push Not at h; exact hx1 ⟨hxu, h⟩
        have hy3 : y = p' ∨ y = q' := by
          by_contra h; push Not at h; exact hy1 ⟨hyu, h⟩
        rcases hx3 with h | h <;> rcases hy3 with h' | h' <;> subst h <;> subst h'
        exacts [irr _ hxy, hpq' hxy, hpq' (sym _ _ hxy), irr _ hxy]
    obtain ⟨x, hx, y, hy, hxy, hs, _⟩ := bad u u
    obtain ⟨⟨x1, x2, x3⟩, ⟨y1, y2, y3⟩, ⟨x4, x5⟩, ⟨y4, y5⟩⟩ := inRest x hx y hy hxy hs
    have hxyne : x ≠ y := fun h => irr y (by rw [h] at hxy; exact hxy)
    by_cases npp : p' = q'
    · -- the second neighbours of `x` and `y`
      have nb' : ∀ w ∈ N, r p' w → w = p ∨ w = q := by
        obtain ⟨t, _, _, _, nt⟩ := other p' hp' p hp (sym _ _ hpp')
        have : q = t := by
          rcases nt q hq (sym _ _ (by rw [npp]; exact hqq')) with h | h
          exacts [(hqp h).elim, h]
        rw [this]; exact nt
      have fresh : ∀ x ∈ N, x ≠ u → x ≠ p' → x ≠ p → x ≠ q → ∀ z ∈ N, r x z →
          z ≠ u ∧ z ≠ p' ∧ z ≠ p ∧ z ≠ q := by
        intro x hx x1 x2 x4 x5 z _ hxz
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
        · rcases nu x hx (sym _ _ hxz) with h | h; exacts [x4 h, x5 h]
        · rcases nb' x hx (sym _ _ hxz) with h | h; exacts [x4 h, x5 h]
        · rcases np x hx (sym _ _ hxz) with h | h; exacts [x1 h, x2 h]
        · rcases nq x hx (sym _ _ hxz) with h | h; exacts [x1 h, x2 (h.trans npp.symm)]
      obtain ⟨z, hz, hzy, hxz, _⟩ := other x hx y hy hxy
      obtain ⟨w, hw, hwx, hyw, _⟩ := other y hy x hx (sym _ _ hxy)
      obtain ⟨z1, z2, z4, z5⟩ := fresh x hx x1 x2 x4 x5 z hz hxz
      obtain ⟨w1, w2, w4, w5⟩ := fresh y hy y1 y2 y4 y5 w hw hyw
      have hzx : z ≠ x := fun h => irr x (by rw [h] at hxz; exact hxz)
      have hwy : w ≠ y := fun h => irr y (by rw [h] at hyw; exact hyw)
      have hzw : z ≠ w := fun h => tf x hx y hy z hz hxy hxz (by rw [h]; exact hyw)
      refine eight [u, p, q, p', x, y, z, w] ?_ rfl ?_
      · simp [eup, euq, hp'u.symm, hqp.symm, e1.symm, e2.symm,
          x1.symm, x2.symm, x4.symm, x5.symm, y1.symm, y2.symm, y4.symm,
          y5.symm, z1.symm, z2.symm, z4.symm, z5.symm, w1.symm, w2.symm, w4.symm, w5.symm,
          hxyne, hzy.symm, hzx.symm, hwx.symm, hwy.symm, hzw]
      · simp [hu, hp, hq, hp', hx, hy, hz, hw]
    · obtain ⟨a, ha, b, hb, hab, hs', hne⟩ := bad x y
      obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨a4, a5⟩, ⟨b4, b5⟩⟩ := inRest a ha b hb hab hs'
      have habne : a ≠ b := fun h => irr b (by rw [h] at hab; exact hab)
      have third : ∀ z ∈ N, z ≠ u → z ≠ p' → z ≠ q' → z ≠ p → z ≠ q → z = x ∨ z = y := by
        intro z hz z1 z2 z3 z4 z5
        by_contra hcon
        push Not at hcon
        refine eight [u, p, q, p', q', x, y, z] ?_ rfl ?_
        · simp [eup, euq, hp'u.symm, hq'u.symm, hqp.symm, e1.symm, e2.symm, e3.symm, e4.symm, npp,
            x1.symm, x2.symm, x3.symm, x4.symm, x5.symm, y1.symm, y2.symm, y3.symm, y4.symm,
            y5.symm, z1.symm, z2.symm, z3.symm, z4.symm, z5.symm, hcon.1.symm, hxyne,
            hcon.2.symm]
        · simp [hu, hp, hq, hp', hq', hx, hy, hz]
      rcases third a ha a1 a2 a3 a4 a5 with h | h <;>
        rcases third b hb b1 b2 b3 b4 b5 with h' | h'
      exacts [habne (h.trans h'.symm), hne (Or.inl ⟨h, h'⟩), hne (Or.inr ⟨h, h'⟩),
        habne (h.trans h'.symm)]

/-- **Eight-neighbour bound** without any catalogue: a triangle-free graph of minimum degree
two that is not near-bipartite has at least eight vertices. -/
theorem eight_of_not_near {V : Type} (N : Finset V) (r : V → V → Prop)
    (sym : ∀ x y, r x y → r y x)
    (tf : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, r x y → r x z → r y z → False)
    (irr : ∀ x, ¬ r x x) (h2 : ∀ x ∈ N, 2 ≤ (N.filter (fun y => r x y)).card)
    (hne : N.Nonempty) (hnot : ¬ Near N r) : 8 ≤ N.card := by
  by_contra! hlt
  let d : V → ℕ := fun x => (N.filter (fun y => r x y)).card
  obtain ⟨u, hu, hmax⟩ := exists_max_image N d hne
  by_cases h3 : 3 ≤ d u
  · obtain ⟨m, hm, h4⟩ := link7 N r sym tf irr d (fun _ _ => rfl) hnot u hu (by omega)
    obtain ⟨m', hm', h5⟩ : ∃ m' ∈ N, 4 ≤ d m' := ⟨m, hm, h4⟩
    have hu4 : 4 ≤ d u := le_trans h4 (hmax m hm)
    -- with degree four at most two vertices remain, which cannot carry a path
    have := link_small N r sym tf irr hnot u hu
    change d u + 4 ≤ N.card at this
    omega
  · refine hnot (two_regular_near N r sym tf irr (fun x hx => ?_) (by omega) u hu)
    have h := h2 x hx
    have h' : d x ≤ d u := hmax x hx
    change d x = 2
    change 2 ≤ d x at h
    omega

/-- Local discharging. `r` is the link relation on the neighbour set `N`, with degrees `d ≥ 2`.
Every vertex of degree `h ≥ 4` has at least `2 (h - 3)` neighbours of degree two. -/
theorem discharge {V : Type} (N : Finset V) (r : V → V → Prop)
    (sym : ∀ x y, r x y → r y x) (d : V → ℕ)
    (hd : ∀ x ∈ N, d x = (N.filter (fun y => r x y)).card) (h2 : ∀ x ∈ N, 2 ≤ d x)
    (hh : ∀ x ∈ N, 4 ≤ d x → 2 * (d x - 3) ≤ (N.filter (fun y => r x y ∧ d y = 2)).card) :
    ∑ x ∈ N, d x ≤ 3 * N.card ∧
    (3 * N.card ≤ ∑ x ∈ N, d x →
      (∀ y ∈ N, d y = 2 → ∀ x ∈ N, r y x → 4 ≤ d x) ∧
      ∀ x ∈ N, 4 ≤ d x → 2 ≤ (N.filter (fun y => r x y ∧ d y = 2)).card) := by
  set Hi := N.filter (fun x => 4 ≤ d x) with hHi
  set Lo := N.filter (fun x => d x = 2) with hLo
  -- incidences between high and low vertices
  have swap : ∑ x ∈ Hi, (N.filter (fun y => r x y ∧ d y = 2)).card =
      ∑ y ∈ Lo, (N.filter (fun x => r y x ∧ 4 ≤ d x)).card := by
    have e1 : ∀ x, (N.filter (fun y => r x y ∧ d y = 2)).card =
        ∑ y ∈ Lo, if r x y then 1 else 0 := by
      intro x
      rw [sum_boole, hLo, filter_filter]; simp [and_comm]
    have e2 : ∀ y, (N.filter (fun x => r y x ∧ 4 ≤ d x)).card =
        ∑ x ∈ Hi, if r x y then 1 else 0 := by
      intro y
      rw [sum_boole, hHi, filter_filter]
      simp only [Nat.cast_id]
      congr 1; ext x; simp only [mem_filter]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨a, c, sym _ _ b⟩
      · rintro ⟨a, b, c⟩; exact ⟨a, sym _ _ c, b⟩
    simp_rw [e1, e2]
    exact sum_comm
  have up : ∀ y ∈ Lo, (N.filter (fun x => r y x ∧ 4 ≤ d x)).card ≤ 2 := by
    intro y hy
    rw [hLo, mem_filter] at hy
    rw [← hy.2, hd y hy.1]
    exact card_le_card fun x hx => by
      rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
  have lo : 2 * ∑ x ∈ Hi, (d x - 3) ≤ ∑ x ∈ Hi, (N.filter (fun y => r x y ∧ d y = 2)).card := by
    rw [mul_sum]
    exact sum_le_sum fun x hx => by
      rw [hHi, mem_filter] at hx; exact hh x hx.1 hx.2
  have upS : ∑ y ∈ Lo, (N.filter (fun x => r y x ∧ 4 ≤ d x)).card ≤ 2 * Lo.card := by
    have := sum_le_card_nsmul Lo _ 2 up
    simpa [mul_comm] using this
  have tot : ∑ x ∈ N, d x + Lo.card = 3 * N.card + ∑ x ∈ Hi, (d x - 3) := by
    have a1 : Lo.card = ∑ x ∈ N, if d x = 2 then 1 else 0 := by simp [hLo]
    have a2 : ∑ x ∈ Hi, (d x - 3) = ∑ x ∈ N, if 4 ≤ d x then d x - 3 else 0 := by
      rw [hHi, sum_filter]
    have a3 : 3 * N.card = ∑ _x ∈ N, 3 := by simp [mul_comm]
    rw [a1, a2, a3, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    have := h2 x hx
    split_ifs <;> omega
  refine ⟨by omega, fun heq => ⟨?_, ?_⟩⟩
  · intro y hy hy2 x hx hyx
    have hyL : y ∈ Lo := by simp [hLo, hy, hy2]
    have full : (N.filter (fun x => r y x ∧ 4 ≤ d x)).card = 2 := by
      by_contra hne
      have : ∑ y ∈ Lo, (N.filter (fun x => r y x ∧ 4 ≤ d x)).card < ∑ _y ∈ Lo, 2 :=
        sum_lt_sum up ⟨y, hyL, lt_of_le_of_ne (up y hyL) hne⟩
      simp at this
      omega
    have hsub : N.filter (fun x => r y x ∧ 4 ≤ d x) ⊆ N.filter (fun x => r y x) :=
      fun z hz => by rw [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1⟩
    have heq' := eq_of_subset_of_card_le hsub (by rw [← hd y hy, hy2, full])
    have : x ∈ N.filter (fun x => r y x) := by simp [hx, hyx]
    rw [← heq', mem_filter] at this
    exact this.2.2
  · intro x hx h4
    have := hh x hx h4
    omega


/- ## Order 63 -/

/-- Core neighbours. -/
noncomputable def nC (C : SimpleGraph V) (b : V) : Finset V := univ.filter (fun u => C.Adj b u)

/-- Core codegree: the degree of `x` in the core link of `b`. -/
noncomputable def dC (C : SimpleGraph V) (b x : V) : ℕ :=
  ((nC C b).filter (fun y => C.Adj x y)).card

lemma dC_comm (C : SimpleGraph V) (b x : V) : dC C b x = dC C x b := by
  unfold dC nC
  congr 1; ext y; simp [and_comm]

/-- **No critical core at order 63 or above.** The inputs about the core are: no bare edges,
degree at least eight, two triangles on each edge, the density bound, links that are not
near-bipartite, the pivot bound at full vertices, and no good colouring. -/
theorem no_core63 (hG : G.CliqueFree 4) (hn : 63 ≤ Fintype.card V)
    (no13 : ∀ U, FreeA G U → U.card ≤ 12)
    (C : SimpleGraph V) (hCb : ∀ x y, C.Adj x y → G.Adj x y ∧ ¬ Bare G x y)
    (hC8 : ∀ x y, C.Adj x y → 8 ≤ (nC C x).card)
    (htwo : ∀ b x, C.Adj b x → 2 ≤ dC C b x)
    (hdens : ∑ b, 3 * (nC C b).card ≤ ∑ b, ∑ x ∈ nC C b, dC C b x)
    (hnear : ∀ b x, C.Adj b x → ¬ Near (nC C b) C.Adj)
    (hpiv : ∀ b, (univ.filter (fun u => G.Adj b u)).card = 12 →
      ∑ x ∈ nC C b, dC C b x + 7 * (nC C b).card ≤ 88)
    (hbad : ¬ ∃ K, Good C K)
    (E34 : MinE 34 8 129) (E35 : MinE 35 8 140) (R34 : Ram 9 4) (R37 : Ram 23 7)
    (R38 : Ram 29 8) (R39 : Ram 36 9) (col : Col8) : False := by
  have hCG : C ≤ G := fun x y h => (hCb x y h).1
  have mN : ∀ b x, x ∈ nC C b ↔ C.Adj b x := by intro b x; simp [nC]
  have nb : ∀ v, (univ.filter (fun u => G.Adj v u)).card ≤ 12 := by
    intro v
    refine no13 _ ⟨?_, ?_⟩
    · intro x hx y hy hb
      simp at hx hy; exact hb.2 v hx.symm hy.symm
    · intro x hx y hy z hz h1 h2 h3
      simp at hx hy hz
      exact no_k4 hG hx hy hz h1 h2 h3
  have dcod : ∀ b x, dC C b x ≤ cod G b x := by
    intro b x
    apply card_le_card
    intro y hy
    simp only [nC, mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨hCG hy.1, hCG hy.2⟩
  let wt : V → V → ℕ := fun b x => if 4 ≤ dC C b x then 2 else if 3 ≤ dC C b x then 1 else 0
  have score : ∀ b, ∀ L J : Finset V, L.card = 3 → L ⊆ J → (∀ x ∈ J, C.Adj b x) →
      (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) →
      J.card + (12 - (univ.filter (fun u => G.Adj b u)).card) + ∑ x ∈ L, wt b x ≤ 7 := by
    intro b L J hL hLJ hJ hi
    refine star_score63 hG hn no13 C hCb hC8 b L J hL hLJ hJ hi (wt b) ?_ E34 E35 R37 R38 R39 col
    intro x hx
    have h2 := htwo b x (hJ x (hLJ hx))
    have hc := dcod b x
    simp only [wt, keep]
    split_ifs <;> omega
  -- common core neighbours of an edge are independent
  have cind : ∀ b u, C.Adj b u → ∀ x ∈ (nC C b).filter (fun y => C.Adj u y),
      ∀ y ∈ (nC C b).filter (fun y => C.Adj u y), ¬ G.Adj x y := by
    intro b u hbu x hx y hy h
    rw [mem_filter, mN] at hx hy
    exact no_k4 hG (hCG hbu) (hCG hx.1) (hCG hy.1) (hCG hx.2) (hCG hy.2) h
  have hh : ∀ b, ((univ.filter (fun u => G.Adj b u)).card < 12 ∨ (nC C b).card ≤ 8) →
      ∀ u ∈ nC C b, 4 ≤ dC C b u →
      2 * (dC C b u - 3) ≤ ((nC C b).filter (fun y => C.Adj u y ∧ dC C b y = 2)).card := by
    intro b hb u hu h4
    have hbu := (mN b u).1 hu
    rcases hb with hnf | h8
    · set J := (nC C b).filter (fun y => C.Adj u y) with hJ
      have hJc : J.card = dC C b u := rfl
      have hJC : ∀ x ∈ J, C.Adj b x := fun x hx => by
        rw [hJ, mem_filter, mN] at hx; exact hx.1
      set H := J.filter (fun y => 3 ≤ dC C b y) with hH
      have hlow : (nC C b).filter (fun y => C.Adj u y ∧ dC C b y = 2) =
          J.filter (fun y => ¬ 3 ≤ dC C b y) := by
        ext y
        simp only [hJ, mem_filter]
        constructor
        · rintro ⟨a, b', c⟩; exact ⟨⟨a, b'⟩, by omega⟩
        · rintro ⟨⟨a, b'⟩, c⟩
          have := htwo b y ((mN b y).1 a)
          exact ⟨a, b', by omega⟩
      have hsum := card_filter_add_card_filter_not (s := J) (fun y => 3 ≤ dC C b y)
      rw [← hH] at hsum
      rw [hlow]
      have wt1 : ∀ x ∈ H, 1 ≤ wt b x := by
        intro x hx
        have := (mem_filter.1 hx).2
        simp only [wt]; split_ifs <;> omega
      by_cases hk : 3 ≤ H.card
      · obtain ⟨L, hLH, hL3⟩ := exists_subset_card_eq hk
        have := score b L J hL3 (hLH.trans (filter_subset _ _)) hJC (cind b u hbu)
        have hw : L.card ≤ ∑ x ∈ L, wt b x := by
          rw [card_eq_sum_ones]; exact sum_le_sum fun x hx => wt1 x (hLH hx)
        omega
      · obtain ⟨L, hHL, hLJ, hL3⟩ := exists_subsuperset_card_eq
          (filter_subset (fun y => 3 ≤ dC C b y) J) (show H.card ≤ 3 by omega)
          (show 3 ≤ J.card by omega)
        have := score b L J hL3 hLJ hJC (cind b u hbu)
        have hw : H.card ≤ ∑ x ∈ L, wt b x := by
          rw [card_eq_sum_ones]
          exact (sum_le_sum wt1).trans (sum_le_sum_of_subset hHL)
        omega
    · refine link8 (nC C b) C.Adj (fun _ _ h => h.symm) ?_ (fun x h => h.ne rfl) (dC C b)
        (fun _ _ => rfl) (fun x hx => htwo b x ((mN b x).1 hx)) h8 (hnear b u hbu) u hu h4
      intro x hx y hy z hz h1 h2 h3
      rw [mN] at hx hy hz
      exact no_k4 hG (hCG hx) (hCG hy) (hCG hz) (hCG h1) (hCG h2) (hCG h3)
  have dis := fun b hb => discharge (nC C b) C.Adj (fun _ _ h => h.symm) (dC C b)
    (fun _ _ => rfl) (fun x hx => htwo b x ((mN b x).1 hx)) (hh b hb)
  -- a full centre of core degree at least nine is strictly deficient
  have strict : ∀ b, ¬ ((univ.filter (fun u => G.Adj b u)).card < 12 ∨ (nC C b).card ≤ 8) →
      ∑ x ∈ nC C b, dC C b x < 3 * (nC C b).card := by
    intro b hb
    push Not at hb
    have := hpiv b (by have := nb b; omega)
    omega
  have le : ∀ b, ∑ x ∈ nC C b, dC C b x ≤ 3 * (nC C b).card := by
    intro b
    by_cases hb : (univ.filter (fun u => G.Adj b u)).card < 12 ∨ (nC C b).card ≤ 8
    · exact (dis b hb).1
    · exact (strict b hb).le
  have eq : ∀ b, 3 * (nC C b).card ≤ ∑ x ∈ nC C b, dC C b x := by
    intro b
    by_contra! hlt
    have : ∑ b, ∑ x ∈ nC C b, dC C b x < ∑ b, 3 * (nC C b).card :=
      sum_lt_sum (fun b _ => le b) ⟨b, mem_univ b, hlt⟩
    omega
  have typ : ∀ b, (univ.filter (fun u => G.Adj b u)).card < 12 ∨ (nC C b).card ≤ 8 := by
    intro b; by_contra hb
    have := strict b hb
    have := eq b
    omega
  have str := fun b => (dis b (typ b)).2 (eq b)
  -- no high codegree
  have low : ∀ b u, C.Adj b u → dC C b u ≤ 3 := by
    intro b u hbu
    by_contra! h4
    have h4' : 4 ≤ dC C u b := by rw [dC_comm]; omega
    have h2 := (str u).2 b ((mN u b).2 hbu.symm) h4'
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < _ from h2)
    have high : ∀ x ∈ (nC C u).filter (fun y => C.Adj b y ∧ dC C u y = 2), 4 ≤ dC C b x := by
      intro x hx
      rw [mem_filter, mN] at hx
      obtain ⟨hux, hbx, h2x⟩ := hx
      have := (str x).1 u ((mN x u).2 hux.symm) (by rw [dC_comm]; exact h2x) b
        ((mN x b).2 hbx.symm) hbu.symm
      rwa [dC_comm] at this
    set J := (nC C b).filter (fun y => C.Adj u y) with hJ
    have hJc : J.card = dC C b u := rfl
    have inJ : ∀ x ∈ (nC C u).filter (fun y => C.Adj b y ∧ dC C u y = 2), x ∈ J := by
      intro x hx
      rw [mem_filter, mN] at hx
      rw [hJ, mem_filter, mN]; exact ⟨hx.2.1, hx.1⟩
    have hsub : ({x, y} : Finset V) ⊆ J := by
      intro t ht
      rw [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      exacts [inJ _ hx, inJ _ hy]
    obtain ⟨L, hL1, hLJ, hL3⟩ := exists_subsuperset_card_eq hsub
      (show ({x, y} : Finset V).card ≤ 3 by rw [card_pair hxy]; omega)
      (show 3 ≤ J.card by omega)
    have hs := score b L J hL3 hLJ (fun t ht => by
      rw [hJ, mem_filter, mN] at ht; exact ht.1) (cind b u hbu)
    have hw : wt b x + wt b y ≤ ∑ t ∈ L, wt b t := by
      rw [← sum_pair hxy]; exact sum_le_sum_of_subset hL1
    have wx : wt b x = 2 := by simp [wt, high x hx]
    have wy : wt b y = 2 := by simp [wt, high y hy]
    omega
  have three : ∀ b x, C.Adj b x → 3 ≤ dC C b x := by
    intro b x hbx
    by_contra! hlt
    have : ∑ x ∈ nC C b, dC C b x < ∑ _x ∈ nC C b, 3 :=
      sum_lt_sum (fun y hy => low b y ((mN b y).1 hy)) ⟨x, (mN b x).2 hbx, hlt⟩
    have := eq b
    simp at *
    omega
  -- core degrees are at most eight
  have deg8 : ∀ b, (nC C b).card ≤ 8 := by
    intro b
    rcases typ b with hnf | h8
    · by_contra! h9
      obtain ⟨J, hJN, hJ4, hJi⟩ := R34.on (F := G) (nC C b) (by omega) (by
        intro x hx y hy z hz h1 h2 h3
        rw [mN] at hx hy hz
        exact no_k4 hG (hCG hx) (hCG hy) (hCG hz) h1 h2 h3)
      obtain ⟨L, hLJ, hL3⟩ := exists_subset_card_eq (show 3 ≤ J.card by omega)
      have hJC : ∀ x ∈ J, C.Adj b x := fun x hx => (mN b x).1 (hJN hx)
      have hs := score b L J hL3 hLJ hJC hJi
      have hw : L.card ≤ ∑ x ∈ L, wt b x := by
        rw [card_eq_sum_ones]
        refine sum_le_sum fun x hx => ?_
        have := three b x (hJC x (hLJ hx))
        simp only [wt]; split_ifs <;> omega
      omega
    · exact h8
  refine hbad (col V C (hG.anti hCG) fun v => ?_)
  rw [← card_neighborFinset_eq_degree]
  refine le_trans (card_le_card ?_) (deg8 v)
  intro x hx
  rw [mN]; simpa using hx

/-- R(3,3) ≤ 6 on a subset. -/
lemma indep3 {W : Type} (F : SimpleGraph W)
    (tf : ∀ x y z, F.Adj x y → F.Adj x z → F.Adj y z → False) (S : Finset W) (hS : 6 ≤ S.card) :
    ∃ T ⊆ S, T.card = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y := by
  obtain ⟨v, hv⟩ := card_pos.1 (show 0 < S.card by omega)
  have h1 := card_filter_add_card_filter_not (s := S.erase v) (fun u => F.Adj v u)
  have h2 := card_erase_of_mem hv
  by_cases h3 : 3 ≤ ((S.erase v).filter (fun u => F.Adj v u)).card
  · obtain ⟨T, hT, hc⟩ := exists_subset_card_eq h3
    refine ⟨T, fun x hx => mem_of_mem_erase (mem_filter.1 (hT hx)).1, hc, ?_⟩
    intro x hx y hy h
    exact tf v x y (mem_filter.1 (hT hx)).2 (mem_filter.1 (hT hy)).2 h
  · obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := two_lt_card.1
      (show 2 < ((S.erase v).filter (fun u => ¬ F.Adj v u)).card by omega)
    have mk : ∀ a b, a ∈ (S.erase v).filter (fun u => ¬ F.Adj v u) →
        b ∈ (S.erase v).filter (fun u => ¬ F.Adj v u) → a ≠ b → ¬ F.Adj a b →
        ∃ T ⊆ S, T.card = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y := by
      intro a b ha hb hab nab
      rw [mem_filter, mem_erase] at ha hb
      refine ⟨{v, a, b}, ?_, ?_, ?_⟩
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        exacts [hv, ha.1.2, hb.1.2]
      · rw [card_insert_of_notMem (by simp [ha.1.1.symm, hb.1.1.symm]), card_pair hab]
      · intro x hx y hy h
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        exacts [h.ne rfl, ha.2 h, hb.2 h, ha.2 h.symm, h.ne rfl, nab h, hb.2 h.symm,
          nab h.symm, h.ne rfl]
    by_cases a1 : F.Adj p q
    · by_cases a2 : F.Adj p r
      · exact mk q r hq hr hqr fun a3 => tf p q r a1 a2 a3
      · exact mk p r hp hr hpr a2
    · exact mk p q hp hq hpq a1

/-- R(3,4) ≤ 9. -/
theorem ram34 : Ram 9 4 := by
  -- exact order nine
  have nine : ∀ (W : Type) [Fintype W] (F : SimpleGraph W), Fintype.card W = 9 →
      F.CliqueFree 3 → ∃ T : Finset W, T.card = 4 ∧ ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y := by
    intro W _ F h9 hF
    have tf : ∀ x y z, F.Adj x y → F.Adj x z → F.Adj y z → False := fun x y z h1 h2 h3 =>
      hF {x, y, z} (is3Clique_iff.2 ⟨x, y, z, h1, h2, h3, rfl⟩)
    by_contra hcon
    have up : ∀ v, F.degree v ≤ 3 := by
      intro v
      by_contra! h
      rw [← card_neighborFinset_eq_degree] at h
      obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (show 4 ≤ (F.neighborFinset v).card by omega)
      refine hcon ⟨T, hc, fun x hx y hy hxy => ?_⟩
      exact tf v x y ((F.mem_neighborFinset v x).1 (hT hx))
        ((F.mem_neighborFinset v y).1 (hT hy)) hxy
    have down : ∀ v, 3 ≤ F.degree v := by
      intro v
      by_contra! h
      have hc : 6 ≤ (univ \ insert v (F.neighborFinset v)).card := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, h9]
        have := card_insert_le v (F.neighborFinset v)
        rw [card_neighborFinset_eq_degree] at this
        omega
      obtain ⟨T, hT, h3, hi⟩ := indep3 F tf _ hc
      have hv : ∀ x ∈ T, x ≠ v ∧ ¬ F.Adj v x := by
        intro x hx; simpa [not_or] using hT hx
      refine hcon ⟨insert v T, ?_, ?_⟩
      · rw [card_insert_of_notMem fun h => (hv v h).1 rfl, h3]
      · intro x hx y hy hxy
        rw [mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        exacts [hxy.ne rfl, (hv y hy).2 hxy, (hv x hx).2 hxy.symm, hi x hx y hy hxy]
    have h := F.sum_degrees_eq_twice_card_edges
    rw [sum_congr rfl (fun v _ => le_antisymm (up v) (down v))] at h
    simp [h9] at h
    omega
  intro W _ F hW hF
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq (show 9 ≤ (univ : Finset W).card by simpa using hW)
  obtain ⟨T, hT, hi⟩ := nine S (adjOn F S) (by simpa using hS) (by
    intro U hU
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.1 hU
    exact hF {a.1, b.1, c.1} (is3Clique_iff.2 ⟨a, b, c, hab, hac, hbc, rfl⟩))
  refine ⟨T.map (Function.Embedding.subtype _), by simpa using hT, ?_⟩
  intro x hx y hy
  simp at hx hy
  obtain ⟨_, hx2⟩ := hx
  obtain ⟨_, hy2⟩ := hy
  exact hi _ hx2 _ hy2

/- ## Core extraction and the problem statement -/

/-- Seymour's density bound for a minimal uncolourable graph: edges ≤ triangles. -/
def Density : Prop := ∀ (W : Type) [Fintype W] (C : SimpleGraph W), (¬ ∃ K, Good C K) →
  (∀ C' < C, ∃ K, Good C' K) → ∑ b, 3 * (nC C b).card ≤ ∑ b, ∑ x ∈ nC C b, dC C b x

/-- The pivot bound at a vertex of ambient degree twelve. -/
def Pivot : Prop := ∀ (W : Type) [Fintype W] (G C : SimpleGraph W), G.CliqueFree 4 →
  (∀ U, FreeA G U → U.card ≤ 12) → (∀ x y, C.Adj x y → G.Adj x y ∧ ¬ Bare G x y) →
  (∀ x y, C.Adj x y → 8 ≤ (nC C x).card) → (∀ b x, C.Adj b x → 2 ≤ dC C b x) →
  ∀ b, (univ.filter (fun u => G.Adj b u)).card = 12 →
    ∑ x ∈ nC C b, dC C b x + 7 * (nC C b).card + 4 * Fintype.card W ≤ 340

/-- In a minimal uncolourable graph every edge is in two triangles. -/
lemma two_triangles {C : SimpleGraph V} (hbad : ¬ ∃ K, Good C K)
    (hmin : ∀ C' < C, ∃ K, Good C' K) {x y : V} (hxy : C.Adj x y) (p : V) :
    ∃ z, C.Adj x z ∧ C.Adj y z ∧ z ≠ p := by
  by_contra hcon
  push Not at hcon
  apply hbad
  have hle : C.deleteEdges {s(x, y)} ≤ C := C.deleteEdges_le _
  have hlt : C.deleteEdges {s(x, y)} < C := by
    refine lt_of_le_of_ne hle fun h => ?_
    have h' : (C.deleteEdges {s(x, y)}).Adj x y := by rw [h]; exact hxy
    simp at h'
  obtain ⟨K, hK⟩ := hmin _ hlt
  let K' : SimpleGraph V :=
    { Adj := fun a b => a ≠ b ∧ if s(a, b) = s(x, y) then ¬ K.Adj x p else K.Adj a b
      symm := ⟨by
        intro a b h
        refine ⟨h.1.symm, ?_⟩
        rw [Sym2.eq_swap (a := b) (b := a), K.adj_comm b a]; exact h.2⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  have keepK : ∀ a b, s(a, b) ≠ s(x, y) → (K'.Adj a b ↔ K.Adj a b) := by
    intro a b h
    simp only [K', h, if_false]
    exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
  have new : K'.Adj x y ↔ ¬ K.Adj x p := by simp [K', hxy.ne]
  have hBk : ∀ a b, s(a, b) ≠ s(x, y) → C.Adj a b → (C.deleteEdges {s(x, y)}).Adj a b := by
    intro a b h hab; simp [hab]; simpa using h
  have thru : ∀ z, C.Adj x z → C.Adj y z → T K' x y z := by
    intro z hxz hyz
    obtain rfl := hcon z hxz hyz
    have e : s(x, z) ≠ s(x, y) := by
      intro h; have := (Sym2.congr_right).1 h; exact hyz.ne this.symm
    exact prop2 new (keepK x z e)
  refine ⟨K', ?_⟩
  intro a b c hab hac hbc
  by_cases e1 : s(a, b) = s(x, y)
  · rw [Sym2.eq_iff] at e1
    rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact thru c hac hbc
    · exact (thru c hbc hac).s12
  by_cases e2 : s(a, c) = s(x, y)
  · rw [Sym2.eq_iff] at e2
    rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (thru b hab hbc.symm).s23
    · exact (thru b hbc.symm hab).s12.s23
  by_cases e3 : s(b, c) = s(x, y)
  · rw [Sym2.eq_iff] at e3
    rcases e3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (thru a hab.symm hac.symm).s23.s12
    · exact (thru a hac.symm hab.symm).s12.s23.s12
  rw [keepK _ _ e1, keepK _ _ e2, keepK _ _ e3]
  exact hK a b c (hBk _ _ e1 hab) (hBk _ _ e2 hac) (hBk _ _ e3 hbc)

/-- A free set gives a clique transversal. -/
lemma transversal_of_free {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {k : ℕ}
    (hU : FreeA G U) (hk : k ≤ U.card) : G.cliqueTransversalNumber ≤ n - k := by
  have ht : G.IsCliqueTransversal Uᶜ := by
    intro s hs
    by_contra hcon
    push Not at hcon
    have hsU : ∀ v ∈ s, v ∈ U := fun v hv => by
      have := hcon v hv; simpa using this
    obtain ⟨⟨hcl, hmax⟩, h2⟩ := hs
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < s.card by omega)
    have adj : G.Adj u v := hcl hu hv huv
    have : ∃ z, G.Adj u z ∧ G.Adj v z := by
      by_contra h
      push Not at h
      exact hU.1 u (hsU u hu) v (hsU v hv) ⟨adj, h⟩
    obtain ⟨z, huz, hvz⟩ := this
    by_cases hthird : ∃ w ∈ s, w ≠ u ∧ w ≠ v
    · obtain ⟨w, hw, hwu, hwv⟩ := hthird
      exact hU.2 u (hsU u hu) v (hsU v hv) w (hsU w hw) adj (hcl hu hw hwu.symm)
        (hcl hv hw hwv.symm)
    · push Not at hthird
      have hc : G.IsClique (↑(insert z s) : Set (Fin n)) := by
        rw [coe_insert]
        refine hcl.insert fun t ht _ => ?_
        by_cases htu : t = u
        · subst htu; exact huz.symm
        · rw [hthird t ht htu]; exact hvz.symm
      have hz := hmax hc (subset_insert _ _) (mem_insert_self _ _)
      exact hU.2 u (hsU u hu) v (hsU v hv) z (hsU z hz) adj huz hvz
  have : G.cliqueTransversalNumber ≤ (Uᶜ).card := Nat.sInf_le ⟨Uᶜ, ht, rfl⟩
  rw [card_compl, Fintype.card_fin] at this
  omega

/-- `H n` is attained in each triangle-free graph. -/
lemma H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ S : Finset (Fin n), S.card = Erdos151.H n ∧ ∀ x ∈ S, ∀ y ∈ S, ¬ F.Adj x y := by
  have hne : {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}.Nonempty :=
    ⟨0, fun G _ => ⟨∅, by simp [isNIndepSet_iff]⟩⟩
  have hbd : BddAbove {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
      ∃ s, G.IsNIndepSet k s} := by
    refine ⟨n, fun k hk => ?_⟩
    obtain ⟨s, hs⟩ := hk F hF
    have := card_le_univ s
    rw [hs.card_eq, Fintype.card_fin] at this
    exact this
  obtain ⟨S, hS⟩ := Nat.sSup_mem hne hbd F hF
  refine ⟨S, hS.card_eq, fun x hx y hy h => ?_⟩
  exact hS.isIndepSet hx hy h.ne h

/-- A good colouring gives the bound. -/
lemma bound_of_good {n : ℕ} (G K : SimpleGraph (Fin n)) (hK : Good G K) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  let L : SimpleGraph (Fin n) :=
    { Adj := fun a b => Bare G a b
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun z h1 h2 => h.2 z h2 h1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hLQ : L ≤ G := fun _ _ h => h.1
  obtain ⟨S, hS, hi⟩ := H_attained (Cmp G L K) (cmp_triangleFree hLQ
    (fun x y z h h1 h2 => h.2 z h1 h2) fun x y z a b c => (hK x y z a b c).1)
  have hf := free_of_cmp (L := L) (fun x y z a b c => (hK x y z a b c).2) S hi
  exact transversal_of_free G (U := S) ⟨hf.1, hf.2⟩ hS.ge

/-- Seymour's density bound, by a kernel argument: a vector on the edges that sums to zero on
each triangle colours every triangle that meets its support. -/
theorem density : Density := by
  intro W _ C hbad hmin
  -- edges ≤ triangles
  have key : C.edgeFinset.card ≤ (C.cliqueFinset 3).card := by
    by_contra! hlt
    let f : (C.edgeFinset → ℚ) →ₗ[ℚ] (C.cliqueFinset 3 → ℚ) :=
      { toFun := fun y t => ∑ e : C.edgeFinset, if (∀ v ∈ e.1, v ∈ t.1) then y e else 0
        map_add' := by
          intro y z; ext t
          simp only [Pi.add_apply, ← sum_add_distrib]
          exact sum_congr rfl fun e _ => by split_ifs <;> simp
        map_smul' := by
          intro c y; ext t
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
          exact sum_congr rfl fun e _ => by split_ifs <;> simp }
    have hker : LinearMap.ker f ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, Fintype.card_coe]
      exact hlt
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hker
    rw [LinearMap.mem_ker] at hy
    let Y : Sym2 W → ℚ := fun e => if h : e ∈ C.edgeFinset then y ⟨e, h⟩ else 0
    have hYy : ∀ e : C.edgeFinset, Y e.1 = y e := fun e => by simp only [Y, e.2, dif_pos]
    have tri : ∀ a b c, C.Adj a b → C.Adj a c → C.Adj b c →
        Y s(a, b) + Y s(a, c) + Y s(b, c) = 0 := by
      intro a b c hab hac hbc
      have ht : ({a, b, c} : Finset W) ∈ C.cliqueFinset 3 := by
        rw [mem_cliqueFinset_iff]
        exact is3Clique_iff.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
      have h := congrFun hy ⟨{a, b, c}, ht⟩
      change (∑ e : C.edgeFinset, if (∀ v ∈ e.1, v ∈ ({a, b, c} : Finset W)) then y e else 0) = 0 at h
      have h1 : (∑ e : C.edgeFinset, if (∀ v ∈ e.1, v ∈ ({a, b, c} : Finset W)) then y e else 0)
          = ∑ e ∈ C.edgeFinset, if (∀ v ∈ e, v ∈ ({a, b, c} : Finset W)) then Y e else 0 := by
        rw [← sum_coe_sort C.edgeFinset
          (fun e => if (∀ v ∈ e, v ∈ ({a, b, c} : Finset W)) then Y e else 0)]
        exact sum_congr rfl fun e _ => by rw [hYy]
      rw [h1, ← sum_filter] at h
      have h2 : C.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ ({a, b, c} : Finset W)) =
          {s(a, b), s(a, c), s(b, c)} := by
        ext e
        induction e using Sym2.ind with
        | _ p q =>
          simp only [mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, mem_insert,
            mem_singleton, forall_eq_or_imp, forall_eq, Sym2.eq_iff]
          constructor
          · rintro ⟨hpq, hp, hq⟩
            rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
              first | exact (hpq.ne rfl).elim | simp
          · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
              (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;> simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
      rw [h2, sum_insert, sum_insert, sum_singleton] at h
      · linarith
      · simp only [mem_singleton, Sym2.eq_iff, not_or, not_and]
        exact ⟨fun h => (hab.ne h).elim, fun h => (hac.ne h).elim⟩
      · simp only [mem_insert, mem_singleton, Sym2.eq_iff, not_or, not_and]
        exact ⟨⟨fun _ h => hbc.ne h, fun h => (hac.ne h).elim⟩,
          ⟨fun h => (hab.ne h).elim, fun h => (hac.ne h).elim⟩⟩
    let C' : SimpleGraph W :=
      { Adj := fun a b => C.Adj a b ∧ Y s(a, b) = 0
        symm := ⟨fun a b h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
        loopless := ⟨fun a h => h.1.ne rfl⟩ }
    have hlt' : C' < C := by
      refine lt_of_le_of_ne (fun a b h => h.1) fun he => hy0 ?_
      ext e
      rw [← hYy]
      obtain ⟨e, hee⟩ := e
      induction e using Sym2.ind with
      | _ a b =>
        have hab : C.Adj a b := by simpa using hee
        rw [← he] at hab
        simpa using hab.2
    obtain ⟨K, hK⟩ := hmin C' hlt'
    let K' : SimpleGraph W :=
      { Adj := fun a b => a ≠ b ∧ (0 < Y s(a, b) ∨ (Y s(a, b) = 0 ∧ K.Adj a b))
        symm := ⟨fun a b h => ⟨h.1.symm, by rw [Sym2.eq_swap, K.adj_comm]; exact h.2⟩⟩
        loopless := ⟨fun a h => h.1 rfl⟩ }
    refine hbad ⟨K', ?_⟩
    intro a b c hab hac hbc
    have ht := tri a b c hab hac hbc
    have e1 : K'.Adj a b ↔ 0 < Y s(a, b) ∨ (Y s(a, b) = 0 ∧ K.Adj a b) := by
      simp [K', hab.ne]
    have e2 : K'.Adj a c ↔ 0 < Y s(a, c) ∨ (Y s(a, c) = 0 ∧ K.Adj a c) := by
      simp [K', hac.ne]
    have e3 : K'.Adj b c ↔ 0 < Y s(b, c) ∨ (Y s(b, c) = 0 ∧ K.Adj b c) := by
      simp [K', hbc.ne]
    by_cases hz : Y s(a, b) = 0 ∧ Y s(a, c) = 0 ∧ Y s(b, c) = 0
    · obtain ⟨z1, z2, z3⟩ := hz
      have := hK a b c ⟨hab, z1⟩ ⟨hac, z2⟩ ⟨hbc, z3⟩
      rw [e1, e2, e3, z1, z2, z3]
      simpa using this
    · rw [e1, e2, e3]
      clear e1 e2 e3 tri hYy hy
      generalize Y s(a, b) = u at *
      generalize Y s(a, c) = v at *
      generalize Y s(b, c) = w at *
      constructor
      · rintro ⟨h1, h2, h3⟩
        apply hz
        have g1 : 0 ≤ u := h1.elim le_of_lt fun h => h.1.ge
        have g2 : 0 ≤ v := h2.elim le_of_lt fun h => h.1.ge
        have g3 : 0 ≤ w := h3.elim le_of_lt fun h => h.1.ge
        exact ⟨by linarith, by linarith, by linarith⟩
      · by_contra hcon
        push Not at hcon
        have g1 : u ≤ 0 := hcon.1.1
        have g2 : v ≤ 0 := hcon.2.1.1
        have g3 : w ≤ 0 := hcon.2.2.1
        exact hz ⟨by linarith, by linarith, by linarith⟩
  -- degree sums
  have s1 : ∑ b, (nC C b).card = 2 * C.edgeFinset.card := by
    rw [← C.sum_degrees_eq_twice_card_edges]
    refine sum_congr rfl fun b _ => ?_
    rw [← card_neighborFinset_eq_degree]
    congr 1; ext x; simp [nC]
  let P : Finset (W × W × W) :=
    univ.filter (fun t => C.Adj t.1 t.2.1 ∧ C.Adj t.1 t.2.2 ∧ C.Adj t.2.1 t.2.2)
  have s2 : ∑ b, ∑ x ∈ nC C b, dC C b x = P.card := by
    have : P.card = ∑ b, ∑ x, ∑ y, if C.Adj b x ∧ C.Adj b y ∧ C.Adj x y then 1 else 0 := by
      rw [card_filter, ← univ_product_univ, sum_product]
      refine sum_congr rfl fun b _ => ?_
      rw [← univ_product_univ, sum_product]
    rw [this]
    refine sum_congr rfl fun b _ => ?_
    rw [nC, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : C.Adj b x
    · rw [if_pos h, dC, nC, filter_filter, card_filter]
      exact sum_congr rfl fun y _ => by simp [h]
    · rw [if_neg h]; simp [h]
  have s3 : 6 * (C.cliqueFinset 3).card ≤ P.card := by
    have hmaps : ∀ t ∈ P, ({t.1, t.2.1, t.2.2} : Finset W) ∈ C.cliqueFinset 3 := by
      intro t ht
      simp only [P, mem_filter, mem_univ, true_and] at ht
      rw [mem_cliqueFinset_iff]
      exact is3Clique_iff.2 ⟨_, _, _, ht.1, ht.2.1, ht.2.2, rfl⟩
    rw [card_eq_sum_card_fiberwise hmaps]
    have : ∀ T ∈ C.cliqueFinset 3,
        6 ≤ (P.filter (fun t => ({t.1, t.2.1, t.2.2} : Finset W) = T)).card := by
      intro T hT
      rw [mem_cliqueFinset_iff] at hT
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.1 hT
      have hsub : ({(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} :
          Finset (W × W × W)) ⊆
          P.filter (fun t => ({t.1, t.2.1, t.2.2} : Finset W) = {a, b, c}) := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [P, mem_filter, mem_univ, true_and] <;>
          refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
          first
            | assumption
            | (apply SimpleGraph.Adj.symm; assumption)
            | trivial
            | (ext x; simp only [mem_insert, mem_singleton]; tauto)
      have hc : ({(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} :
          Finset (W × W × W)).card = 6 := by
        have n1 := hab.ne
        have n2 := hac.ne
        have n3 := hbc.ne
        have n1' := hab.ne'
        have n2' := hac.ne'
        have n3' := hbc.ne'
        simp [card_insert_of_notMem, n1, n2, n3, n1', n2', n3']
      rw [← hc]; exact card_le_card hsub
    have := card_nsmul_le_sum _ _ 6 this
    simpa [mul_comm] using this
  rw [← mul_sum, s1, s2]
  omega

/-- The pivot bound. -/
theorem pivot : Pivot := by
  intro W _ G C hG no13 hCb hC8 htwo b hfull
  set S := univ.filter (fun u => G.Adj b u) with hS
  have mS : ∀ u, u ∈ S ↔ G.Adj b u := by intro u; simp [hS]
  have bsym : ∀ {x y}, Bare G x y → Bare G y x :=
    fun h => ⟨h.1.symm, fun z a c => h.2 z c a⟩
  have freeN : ∀ v, FreeA G (univ.filter (fun u => G.Adj v u)) := by
    intro v
    refine ⟨?_, ?_⟩
    · intro x hx y hy hb
      simp at hx hy; exact hb.2 v hx.symm hy.symm
    · intro x hx y hy z hz h1 h2 h3
      simp at hx hy hz
      exact no_k4 hG hx hy hz h1 h2 h3
  have nb : ∀ v, (univ.filter (fun u => G.Adj v u)).card ≤ 12 := fun v => no13 _ (freeN v)
  have Sfree : FreeA G S := freeN b
  set X := univ.filter (fun x => x ≠ b ∧ ¬ G.Adj b x) with hX
  have mX : ∀ x, x ∈ X ↔ x ≠ b ∧ ¬ G.Adj b x := by intro x; simp [hX]
  have XS : ∀ x ∈ X, x ∉ S := fun x hx h => ((mX x).1 hx).2 ((mS x).1 h)
  let A : W → Finset W := fun x => S.filter (fun s => G.Adj x s)
  let B : W → Finset W := fun x => S.filter (fun s => Bare G x s)
  have BA : ∀ x, B x ⊆ A x := fun x s hs => by
    simp only [A, B, mem_filter] at hs ⊢; exact ⟨hs.1, hs.2.1⟩
  -- adjoining `x` to a part of `S`
  have ins : ∀ x ∈ X, ∀ S' ⊆ S, (∀ s ∈ S', ¬ Bare G x s) →
      (∀ s ∈ S', ∀ t ∈ S', G.Adj x s → G.Adj x t → ¬ G.Adj s t) → FreeA G (insert x S') := by
    intro x _ S' hS' h1 h2
    have hf := Sfree.mono hS'
    constructor
    · intro p hp q hq hb
      rw [mem_insert] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      exacts [hb.1.ne rfl, h1 q hq hb, h1 p hp (bsym hb), hf.1 p hp q hq hb]
    · intro p hp q hq r hr a1 a2 a3
      rw [mem_insert] at hp hq hr
      rcases hp with rfl | hp
      · rcases hq with rfl | hq
        · exact a1.ne rfl
        rcases hr with rfl | hr
        · exact a2.ne rfl
        exact h2 q hq r hr a1 a2 a3
      rcases hq with rfl | hq
      · rcases hr with rfl | hr
        · exact a3.ne rfl
        exact h2 p hp r hr a1.symm a3 a2
      rcases hr with rfl | hr
      · exact h2 p hp q hq a2.symm a3.symm a1
      exact hf.2 p hp q hq r hr a1 a2 a3
  -- `S` with `x` is not free
  have notfree : ∀ x ∈ X, (∃ s ∈ S, Bare G x s) ∨
      ∃ s ∈ S, ∃ t ∈ S, G.Adj x s ∧ G.Adj x t ∧ G.Adj s t := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have := no13 _ (ins x hx S subset_rfl hcon.1 hcon.2)
    rw [card_insert_of_notMem (XS x hx), hfull] at this
    omega
  let piv : W → W → Prop := fun x s => s ∈ S ∧ G.Adj x s ∧ FreeA G (insert x (S.erase s))
  let cost : W → ℕ := fun x => (A x).card + (B x).card
  have low : ∀ x ∈ X, 2 ≤ cost x := by
    intro x hx
    rcases notfree x hx with ⟨s, hs, hb⟩ | ⟨s, hs, t, ht, h1, h2, h3⟩
    · have a1 : 0 < (B x).card := card_pos.2 ⟨s, by simp [B, hs, hb]⟩
      have := card_le_card (BA x)
      simp only [cost]; omega
    · have : 1 < (A x).card := one_lt_card.2
        ⟨s, by simp [A, hs, h1], t, by simp [A, ht, h2], h3.ne⟩
      simp only [cost]; omega
  have share : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ s, piv x s → piv y s →
      G.Adj x y ∧ ∃ z ∈ S, z ≠ s ∧ G.Adj x z ∧ G.Adj y z ∧ ¬ G.Adj s z := by
    intro x hx y hy hxy s hxs hys
    have ncard : (insert x (insert y (S.erase s))).card = 13 := by
      have e1 : y ∉ S.erase s := fun h => XS y hy (mem_of_mem_erase h)
      have e2 : x ∉ insert y (S.erase s) := by
        rw [mem_insert, not_or]
        exact ⟨hxy, fun h => XS x hx (mem_of_mem_erase h)⟩
      rw [card_insert_of_notMem e2, card_insert_of_notMem e1, card_erase_of_mem hxs.1, hfull]
    have nf : ¬ FreeA G (insert x (insert y (S.erase s))) := fun h => by
      have := no13 _ h; omega
    have adjxy : G.Adj x y := by
      by_contra nxy
      apply nf
      have := union_free (T := insert x (S.erase s)) (A := {y}) (Z := S.erase s) hxs.2.2
        (by rw [← insert_eq]; exact hys.2.2) (by
          intro t ht htZ a ha
          rw [mem_singleton] at ha; subst ha
          rw [mem_insert] at ht
          rcases ht with rfl | ht
          · exact nxy
          · exact (htZ ht).elim)
      refine this.mono fun t ht => ?_
      simp only [mem_insert, mem_union, mem_singleton] at ht ⊢; tauto
    refine ⟨adjxy, ?_⟩
    by_contra hcon
    push Not at hcon
    have noz : ∀ z ∈ S.erase s, G.Adj x z → ¬ G.Adj y z := by
      intro z hz h1 h2
      rw [mem_erase] at hz
      exact no_k4 hG adjxy hxs.2.1 h1 hys.2.1 h2 (hcon z hz.2 hz.1 h1 h2)
    have nbare : ¬ Bare G x y := fun h => h.2 s hxs.2.1 hys.2.1
    have fx := hxs.2.2
    have fy := hys.2.2
    apply nf
    have mem : ∀ t ∈ insert x (insert y (S.erase s)), t = x ∨ t = y ∨ t ∈ S.erase s := by
      intro t ht; simpa only [mem_insert] using ht
    have inx : ∀ t, t ∈ S.erase s → t ∈ insert x (S.erase s) := fun t h => mem_insert_of_mem h
    have iny : ∀ t, t ∈ S.erase s → t ∈ insert y (S.erase s) := fun t h => mem_insert_of_mem h
    have xx := mem_insert_self x (S.erase s)
    have yy := mem_insert_self y (S.erase s)
    constructor
    · intro p hp q hq hb
      rcases mem p hp with rfl | rfl | hp' <;> rcases mem q hq with rfl | rfl | hq'
      · exact hb.1.ne rfl
      · exact nbare hb
      · exact fx.1 _ xx q (inx q hq') hb
      · exact nbare (bsym hb)
      · exact hb.1.ne rfl
      · exact fy.1 _ yy q (iny q hq') hb
      · exact fx.1 p (inx p hp') _ xx hb
      · exact fy.1 p (iny p hp') _ yy hb
      · exact fx.1 p (inx p hp') q (inx q hq') hb
    · have T1 : ∀ q ∈ insert x (insert y (S.erase s)), ∀ r ∈ insert x (insert y (S.erase s)),
          G.Adj x q → G.Adj x r → G.Adj q r → False := by
        intro q hq r hr a1 a2 a3
        rcases mem q hq with rfl | rfl | hq'
        · exact a1.ne rfl
        · rcases mem r hr with rfl | rfl | hr'
          · exact a2.ne rfl
          · exact a3.ne rfl
          · exact noz r hr' a2 a3
        · rcases mem r hr with rfl | rfl | hr'
          · exact a2.ne rfl
          · exact noz q hq' a1 a3.symm
          · exact fx.2 _ xx q (inx q hq') r (inx r hr') a1 a2 a3
      have T2 : ∀ q ∈ insert x (insert y (S.erase s)), ∀ r ∈ insert x (insert y (S.erase s)),
          G.Adj y q → G.Adj y r → G.Adj q r → False := by
        intro q hq r hr a1 a2 a3
        rcases mem q hq with rfl | rfl | hq'
        · rcases mem r hr with rfl | rfl | hr'
          · exact a3.ne rfl
          · exact a2.ne rfl
          · exact noz r hr' a3 a2
        · exact a1.ne rfl
        · rcases mem r hr with rfl | rfl | hr'
          · exact noz q hq' a3.symm a1
          · exact a2.ne rfl
          · exact fy.2 _ yy q (iny q hq') r (iny r hr') a1 a2 a3
      intro p hp q hq r hr a1 a2 a3
      rcases mem p hp with rfl | rfl | hp'
      · exact T1 q hq r hr a1 a2 a3
      · exact T2 q hq r hr a1 a2 a3
      rcases mem q hq with rfl | rfl | hq'
      · exact T1 p hp r hr a1.symm a3 a2
      · exact T2 p hp r hr a1.symm a3 a2
      rcases mem r hr with rfl | rfl | hr'
      · exact T1 p hp q hq a2.symm a3.symm a1
      · exact T2 p hp q hq a2.symm a3.symm a1
      exact fx.2 p (inx p hp') q (inx q hq') r (inx r hr') a1 a2 a3
  -- every cheap outsider has a pivot
  have cover : ∀ x ∈ X, cost x ≤ 3 → ∃ s, piv x s := by
    intro x hx hc
    have er : ∀ s ∈ A x, (∀ t ∈ S, t ≠ s → ¬ Bare G x t) →
        (∀ t ∈ S, ∀ r ∈ S, t ≠ s → r ≠ s → G.Adj x t → G.Adj x r → ¬ G.Adj t r) →
        ∃ s, piv x s := by
      intro s hs h1 h2
      simp only [A, mem_filter] at hs
      refine ⟨s, hs.1, hs.2, ins x hx _ (erase_subset _ _) ?_ ?_⟩
      · intro t ht; rw [mem_erase] at ht; exact h1 t ht.2 ht.1
      · intro t ht r hr; rw [mem_erase] at ht hr; exact h2 t ht.2 r hr.2 ht.1 hr.1
    by_cases hB : ∃ s ∈ S, Bare G x s
    · obtain ⟨s, hs, hb⟩ := hB
      have b1 : 0 < (B x).card := card_pos.2 ⟨s, by simp [B, hs, hb]⟩
      have b2 := card_le_card (BA x)
      have hsA : s ∈ A x := by simp [A, hs, hb.1]
      have A2 : (A x).card ≤ 2 := by simp only [cost] at hc; omega
      have uniq : ∀ t ∈ S, ∀ r ∈ S, t ≠ s → r ≠ s → G.Adj x t → G.Adj x r → t = r := by
        intro t ht r hr h1 h2 h3 h4
        by_contra hne
        have : 2 < (A x).card := two_lt_card.2 ⟨s, hsA, t, by simp [A, ht, h3], r,
          by simp [A, hr, h4], h1.symm, h2.symm, hne⟩
        omega
      refine er s hsA ?_ ?_
      · intro t ht hts hbt
        have e1 : 1 < (B x).card := one_lt_card.2
          ⟨s, by simp [B, hs, hb], t, by simp [B, ht, hbt], hts.symm⟩
        simp only [cost] at hc; omega
      · intro t ht r hr h1 h2 h3 h4 h5
        exact h5.ne (uniq t ht r hr h1 h2 h3 h4)
    · rcases notfree x hx with h | ⟨s, hs, t, ht, h1, h2, h3⟩
      · exact (hB h).elim
      push Not at hB
      have hA3 : (A x).card ≤ 3 := by simp only [cost] at hc; omega
      have third : ∀ r ∈ S, ∀ r' ∈ S, G.Adj x r → G.Adj x r' → r ≠ s → r ≠ t → r' ≠ s →
          r' ≠ t → r = r' := by
        intro r hr r' hr' a1 a2 n1 n2 n3 n4
        by_contra hne
        have hsub : ({s, t, r, r'} : Finset W) ⊆ A x := by
          intro u hu
          simp only [mem_insert, mem_singleton] at hu
          simp only [A, mem_filter]
          rcases hu with rfl | rfl | rfl | rfl
          exacts [⟨hs, h1⟩, ⟨ht, h2⟩, ⟨hr, a1⟩, ⟨hr', a2⟩]
        have : ({s, t, r, r'} : Finset W).card = 4 := by
          rw [card_insert_of_notMem (by simp [h3.ne, n1.symm, n3.symm]),
            card_insert_of_notMem (by simp [n2.symm, n4.symm]), card_pair hne]
        have := card_le_card hsub
        omega
      have tf : ∀ r, G.Adj x r → G.Adj s r → G.Adj t r → False := fun r a1 a2 a3 =>
        no_k4 hG h1 h2 a1 h3 a2 a3
      by_cases hr : ∃ r ∈ S, G.Adj x r ∧ G.Adj t r ∧ r ≠ s
      · obtain ⟨r, hrS, hxr, htr, hrs⟩ := hr
        refine er t (by simp [A, ht, h2]) (fun u hu _ => hB u hu) ?_
        intro u hu w hw n1 n2 a1 a2 a3
        by_cases us : u = s
        · subst us
          have : w = r := third w hw r hrS a2 hxr a3.ne' n2 hrs htr.ne'
          subst this; exact tf w a2 a3 htr
        by_cases ws : w = s
        · subst ws
          have : u = r := third u hu r hrS a1 hxr a3.ne n1 hrs htr.ne'
          subst this; exact tf u a1 a3.symm htr
        exact a3.ne (third u hu w hw a1 a2 us n1 ws n2)
      · push Not at hr
        refine er s (by simp [A, hs, h1]) (fun u hu _ => hB u hu) ?_
        intro u hu w hw n1 n2 a1 a2 a3
        by_cases ut : u = t
        · subst ut; exact n2 (hr w hw a2 a3)
        by_cases wt : w = t
        · subst wt; exact n1 (hr u hu a1 a3.symm)
        exact a3.ne (third u hu w hw a1 a2 n1 ut n2 wt)
  -- cost two means exclusive use
  have excl : ∀ x ∈ X, cost x = 2 → ∀ y ∈ X, x ≠ y → ∀ s, piv x s → ¬ piv y s := by
    intro x hx hc y hy hxy s hxs hys
    obtain ⟨_, z, hz, hzs, hxz, _, nsz⟩ := share x hx y hy hxy s hxs hys
    have hsA : s ∈ A x := by simp [A, hxs.1, hxs.2.1]
    have hzA : z ∈ A x := by simp [A, hz, hxz]
    have h2 : 1 < (A x).card := one_lt_card.2 ⟨s, hsA, z, hzA, hzs.symm⟩
    have hB0 : (B x).card = 0 := by simp only [cost] at hc; omega
    have hA2 : (A x).card = 2 := by simp only [cost] at hc; omega
    have onlyA : ∀ t ∈ S, G.Adj x t → t = s ∨ t = z := by
      intro t ht hxt
      by_contra hcon
      push Not at hcon
      have : 2 < (A x).card := two_lt_card.2 ⟨s, hsA, z, hzA, t, by simp [A, ht, hxt],
        hzs.symm, hcon.1.symm, hcon.2.symm⟩
      omega
    rcases notfree x hx with ⟨t, ht, hb⟩ | ⟨t, ht, r, hr, a1, a2, a3⟩
    · have : t ∈ B x := by simp [B, ht, hb]
      rw [card_eq_zero.1 hB0] at this; simp at this
    · rcases onlyA t ht a1 with rfl | rfl <;> rcases onlyA r hr a2 with rfl | rfl
      exacts [a3.ne rfl, nsz a3, nsz a3.symm, a3.ne rfl]
  -- the discharging count
  have lower : 4 * X.card ≤ 24 + ∑ x ∈ X, cost x := by
    set Y := X.filter (fun x => cost x ≤ 3) with hY
    have ch : ∀ x, ∃ s, x ∈ Y → piv x s := by
      intro x
      by_cases h : x ∈ Y
      · obtain ⟨s, hs⟩ := cover x (mem_filter.1 h).1 (mem_filter.1 h).2
        exact ⟨s, fun _ => hs⟩
      · exact ⟨x, fun h' => (h h').elim⟩
    choose f hf using ch
    have maps : ∀ x ∈ Y, f x ∈ S := fun x hx => (hf x hx).1
    have fib : ∀ s ∈ S, ∑ x ∈ Y.filter (fun x => f x = s), (4 - cost x) ≤ 2 := by
      intro s _
      set F := Y.filter (fun x => f x = s) with hF
      have inF : ∀ x ∈ F, x ∈ X ∧ piv x s := by
        intro x hx
        rw [hF, mem_filter] at hx
        refine ⟨(mem_filter.1 hx.1).1, ?_⟩
        have := hf x hx.1; rw [hx.2] at this; exact this
      by_cases h2 : ∃ x ∈ F, cost x = 2
      · obtain ⟨x, hx, hc⟩ := h2
        have : F = {x} := by
          rw [eq_singleton_iff_unique_mem]
          refine ⟨hx, fun y hy => ?_⟩
          by_contra hne
          exact excl x (inF x hx).1 hc y (inF y hy).1 (Ne.symm hne) s (inF x hx).2 (inF y hy).2
        rw [this, sum_singleton, hc]
      · push Not at h2
        have c2 : F.card ≤ 2 := by
          by_contra! h3
          obtain ⟨p, hp, q, hq, r, hr, n1, n2, n3⟩ := two_lt_card.1 h3
          have a1 := (share p (inF p hp).1 q (inF q hq).1 n1 s (inF p hp).2 (inF q hq).2).1
          have a2 := (share p (inF p hp).1 r (inF r hr).1 n2 s (inF p hp).2 (inF r hr).2).1
          have a3 := (share q (inF q hq).1 r (inF r hr).1 n3 s (inF q hq).2 (inF r hr).2).1
          exact no_k4 hG a1 a2 (inF p hp).2.2.1 a3 (inF q hq).2.2.1 (inF r hr).2.2.1
        have : ∑ x ∈ F, (4 - cost x) ≤ ∑ _x ∈ F, 1 := sum_le_sum fun x hx => by
          have := low x (inF x hx).1
          have := h2 x hx
          omega
        simp at this
        omega
    have tot : ∑ x ∈ Y, (4 - cost x) ≤ 24 := by
      rw [← sum_fiberwise_of_maps_to maps]
      have := sum_le_card_nsmul S _ 2 fib
      rw [hfull] at this
      simpa using this
    have e1 : ∑ x ∈ X, (4 - cost x) = ∑ x ∈ Y, (4 - cost x) := by
      have h1 := sum_filter_add_sum_filter_not X (fun x => cost x ≤ 3) (fun x => 4 - cost x)
      have h2 : ∑ x ∈ X.filter (fun x => ¬ cost x ≤ 3), (4 - cost x) = 0 :=
        sum_eq_zero fun x hx => by have := (mem_filter.1 hx).2; omega
      rw [h2, add_zero] at h1
      exact h1.symm
    have e2 : ∑ _x ∈ X, 4 ≤ ∑ x ∈ X, ((4 - cost x) + cost x) := sum_le_sum fun x _ => by omega
    rw [sum_add_distrib, e1] at e2
    simp at e2
    omega
  -- upper bound for the total cost
  have swapA : ∑ x ∈ X, (A x).card = ∑ s ∈ S, (X.filter (fun x => G.Adj s x)).card := by
    simp only [A, card_filter]
    rw [sum_comm]
    simp only [G.adj_comm]
  have swapB : ∑ x ∈ X, (B x).card = ∑ s ∈ S, (X.filter (fun x => Bare G s x)).card := by
    simp only [B, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun x _ => ?_
    simp only [show Bare G x s ↔ Bare G s x from ⟨bsym, bsym⟩]
  have degs : ∀ s ∈ S, (X.filter (fun x => G.Adj s x)).card +
      (S.filter (fun x => G.Adj s x)).card ≤ 11 := by
    intro s hs
    have hd : Disjoint (X.filter (fun x => G.Adj s x)) (S.filter (fun x => G.Adj s x)) := by
      rw [Finset.disjoint_left]; intro t ht ht'
      exact XS t (mem_filter.1 ht).1 (mem_filter.1 ht').1
    have hbn : b ∉ X.filter (fun x => G.Adj s x) ∪ S.filter (fun x => G.Adj s x) := by
      simp [hX, hS]
    have hsub : insert b (X.filter (fun x => G.Adj s x) ∪ S.filter (fun x => G.Adj s x)) ⊆
        univ.filter (fun u => G.Adj s u) := by
      intro t ht
      simp only [mem_insert, mem_union, mem_filter, mem_univ, true_and] at ht ⊢
      rcases ht with rfl | h | h
      exacts [((mS s).1 hs).symm, h.2, h.2]
    have := card_le_card hsub
    rw [card_insert_of_notMem hbn, card_union_of_disjoint hd] at this
    have := nb s
    omega
  have bares : ∀ s ∈ S, (X.filter (fun x => Bare G s x)).card + (if C.Adj b s then 7 else 0) ≤ 11 := by
    intro s hs
    split_ifs with h
    · have h8 := hC8 s b h.symm
      have hd : Disjoint (X.filter (fun x => Bare G s x)) (nC C s) := by
        rw [Finset.disjoint_left]; intro t ht ht'
        simp only [nC, mem_filter, mem_univ, true_and] at ht ht'
        exact (hCb s t ht').2 ht.2
      have hsub : X.filter (fun x => Bare G s x) ∪ nC C s ⊆ univ.filter (fun u => G.Adj s u) := by
        intro t ht
        simp only [nC, mem_union, mem_filter, mem_univ, true_and] at ht ⊢
        rcases ht with h | h
        exacts [h.2.1, (hCb s t h).1]
      have := card_le_card hsub
      rw [card_union_of_disjoint hd] at this
      have := nb s
      omega
    · have h1 := degs s hs
      have : (X.filter (fun x => Bare G s x)).card ≤ (X.filter (fun x => G.Adj s x)).card :=
        card_le_card fun t ht => by
          rw [mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.1⟩
      omega
  have upper : ∑ x ∈ X, cost x + ∑ s ∈ S, (S.filter (fun x => G.Adj s x)).card
      + 7 * (nC C b).card ≤ 264 := by
    have u1 := sum_le_card_nsmul S _ 11 degs
    have u2 := sum_le_card_nsmul S _ 11 bares
    rw [sum_add_distrib, hfull] at u1 u2
    have u3 : ∑ s ∈ S, (if C.Adj b s then 7 else 0) = 7 * (nC C b).card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      congr 2
      ext t
      simp only [nC, mem_filter, mem_univ, true_and, mS]
      exact ⟨fun h => h.2, fun h => ⟨(hCb b t h).1, h⟩⟩
    have u4 : ∑ x ∈ X, cost x = ∑ x ∈ X, (A x).card + ∑ x ∈ X, (B x).card := by
      simp only [cost, sum_add_distrib]
    rw [u4, swapA, swapB]
    simp only [smul_eq_mul] at u1 u2
    omega
  have links : ∑ x ∈ nC C b, dC C b x ≤ ∑ s ∈ S, (S.filter (fun x => G.Adj s x)).card := by
    have hsub : nC C b ⊆ S := by
      intro t ht
      simp only [nC, mem_filter, mem_univ, true_and] at ht
      exact (mS t).2 (hCb b t ht).1
    refine le_trans (sum_le_sum fun x _ => ?_) (sum_le_sum_of_subset hsub)
    apply card_le_card
    intro t ht
    rw [mem_filter] at ht ⊢
    exact ⟨hsub ht.1, (hCb x t ht.2).1⟩
  have cX : X.card + 13 = Fintype.card W := by
    have hu : (univ : Finset W) = insert b (S ∪ X) := by
      ext t; simp only [mem_univ, mem_insert, mem_union, mS, mX, true_iff]; tauto
    have hd : Disjoint S X := by
      rw [Finset.disjoint_left]; intro t ht ht'; exact XS t ht' ht
    have hbn : b ∉ S ∪ X := by simp [hS, hX]
    rw [← card_univ, hu, card_insert_of_notMem hbn, card_union_of_disjoint hd, hfull]
    omega
  omega

/-- **Orders 63 and above at threshold thirteen**, from named external inputs. -/
theorem threshold13_ge63 (E34 : MinE 34 8 129) (E35 : MinE 35 8 140)
    (R37 : Ram 23 7) (R38 : Ram 29 8) (R39 : Ram 36 9) (col : Col8) :
    ∀ n, 63 ≤ n → Erdos151.H n = 13 → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  intro n hn hH G hG
  by_cases hfree : ∃ U, FreeA G U ∧ 13 ≤ U.card
  · obtain ⟨U, hU, hc⟩ := hfree
    rw [hH]; exact transversal_of_free G hU hc
  by_cases hcol : ∃ K, Good G K
  · obtain ⟨K, hK⟩ := hcol
    exact bound_of_good G K hK
  exfalso
  have no13 : ∀ U, FreeA G U → U.card ≤ 12 := by
    intro U hU; by_contra! h; exact hfree ⟨U, hU, h⟩
  -- a minimal uncolourable subgraph
  obtain ⟨C, hCG, hCm⟩ := Finite.exists_le_minimal
    (p := fun C : SimpleGraph (Fin n) => ¬ ∃ K, Good C K) hcol
  have hbad : ¬ ∃ K, Good C K := hCm.prop
  have hmin : ∀ C' < C, ∃ K, Good C' K := by
    intro C' h
    by_contra hb
    exact h.not_ge (hCm.2 hb h.le)
  have hC4 : C.CliqueFree 4 := hG.anti hCG
  have two : ∀ b x, C.Adj b x → 2 ≤ dC C b x := by
    intro b x h
    obtain ⟨z, h1, h2, _⟩ := two_triangles hbad hmin h b
    obtain ⟨z', h1', h2', hne⟩ := two_triangles hbad hmin h z
    refine (show 1 < _ from one_lt_card.2 ⟨z, ?_, z', ?_, hne.symm⟩) <;> simp [nC, *]
  have hCb : ∀ x y, C.Adj x y → G.Adj x y ∧ ¬ Bare G x y := by
    intro x y h
    obtain ⟨z, h1, h2, _⟩ := two_triangles hbad hmin h x
    exact ⟨hCG h, fun hb => hb.2 z (hCG h1) (hCG h2)⟩
  have offle : ∀ v x, C.Adj v x → C.deleteIncidenceSet v < C := by
    intro v x h
    refine lt_of_le_of_ne (C.deleteIncidenceSet_le v) fun he => ?_
    have h' : (C.deleteIncidenceSet v).Adj v x := by rw [he]; exact h
    rw [deleteIncidenceSet_adj] at h'
    exact h'.2.1 rfl
  have hnear : ∀ b x, C.Adj b x → ¬ Near (nC C b) C.Adj := by
    intro b x h hN
    obtain ⟨K, hK⟩ := hmin _ (offle b x h)
    refine hbad (near_extend C b (nC C b) (fun y hy => by simp [nC, hy]) hN K ?_)
    intro x y z hx hy hz h1 h2 h3
    exact hK x y z ((C.deleteIncidenceSet_adj).2 ⟨h1, hx, hy⟩)
      ((C.deleteIncidenceSet_adj).2 ⟨h2, hx, hz⟩) ((C.deleteIncidenceSet_adj).2 ⟨h3, hy, hz⟩)
  have hC8 : ∀ x y, C.Adj x y → 8 ≤ (nC C x).card := by
    intro x y h
    refine eight_of_not_near (nC C x) C.Adj (fun _ _ h => h.symm) ?_ (fun x h => h.ne rfl)
      (fun z hz => two x z (by simpa [nC] using hz)) ⟨y, by simp [nC, h]⟩ (hnear x y h)
    intro p hp q hq t ht h1 h2 h3
    simp only [nC, mem_filter, mem_univ, true_and] at hp hq ht
    exact no_k4 hC4 hp hq ht h1 h2 h3
  refine no_core63 hG (by simpa using hn) no13 C hCb hC8 two (density _ C hbad hmin) hnear ?_ hbad
    E34 E35 ram34 R37 R38 R39 col
  intro b hb
  have := pivot _ G C hG no13 hCb hC8 two b hb
  rw [Fintype.card_fin] at this
  omega

end Erdos151Rooted
#print axioms Erdos151Rooted.residual34
#print axioms Erdos151Rooted.augment35
#print axioms Erdos151Rooted.augment34
#print axioms Erdos151Rooted.star_residual_le
#print axioms Erdos151Rooted.star_charge
#print axioms Erdos151Rooted.star_score63
#print axioms Erdos151Rooted.near_extend
#print axioms Erdos151Rooted.link8
#print axioms Erdos151Rooted.no_core63
#print axioms Erdos151Rooted.threshold13_ge63
