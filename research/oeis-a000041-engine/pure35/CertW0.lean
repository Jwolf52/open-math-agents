import CoreP3Mod
import E39Mod

/-! The first coin of the frozen design: w0 = p(8208) + 2. It is divisible by 7, it is larger than
every core coin, and no core coin divides it. The value is certified by the packed inverse of CoreCert. -/
namespace A000041.F0
open A000041.PT A000041.Core

def W0v : ℕ := 1479052698026268825618238247639186996529845756803731071876149352064790391409147362057685918388689

noncomputable def run0 : Bool := force Y fun y => force (2 ^ (b * N)) fun m =>
  decide (y < m) && decide (y * qpos b J % m = (y * qneg b J + 1) % m) &&
  A000041.Core.allBelow (fun n => decide ((y >>> (b * n)) % 2 ^ b < 2 ^ (b - 1))) N &&
  Nat.beq ((y >>> (b * 8208)) % 2 ^ b + 2) W0v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem run0_true : run0 = true := by decide +kernel

theorem w0_eq : OMA.S_oeis_a000041.a 8208 + 2 = W0v := by
  have h := run0_true
  unfold run0 at h
  rw [force_eq, force_eq] at h
  generalize Y = y at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e : ∀ n, y / (2 ^ b) ^ n % 2 ^ b = (y >>> (b * n)) % 2 ^ b := by
    intro n; rw [Nat.shiftRight_eq_div_pow, pow_mul]
  have cert := certified b N J y (by decide) (by decide) (by decide)
    (by rw [← pow_mul]; exact of_decide_eq_true h1) (by rw [← pow_mul]; exact of_decide_eq_true h2)
    (fun n hn => by
      rw [e]; exact of_decide_eq_true (A000041.Core.allBelow_iff _ N h3 n hn))
  rw [cert 8208 (by decide), e]
  exact Nat.eq_of_beq_eq_true h4

theorem w0_dvd7 : 7 ∣ W0v := by decide +kernel

set_option maxRecDepth 100000 in
theorem w0_core : ∀ x ∈ A000041.CoreP.values, ¬ x ∣ W0v := by decide +kernel

set_option maxRecDepth 100000 in
theorem small' : ∀ p ∈ A000041.CoreP.table, 0 < p.1 ∧ p.1 < 8208 := by decide +kernel

theorem core_lt : ∀ x ∈ A000041.CoreP.Z, x < W0v := by
  intro x hx
  obtain ⟨p, hp, e⟩ := A000041.CoreP.in_table x (List.mem_toFinset.mp hx)
  have h1 := A000041.CoreP.table_eq p hp
  have := A000041.Rama.a_strictMono (i := p.1) (j := 8208) (small' p hp).1 (small' p hp).2
  rw [← e, ← h1, ← w0_eq]; omega

theorem core_ndvd : ∀ x ∈ A000041.CoreP.Z, ¬ x ∣ W0v := fun x hx =>
  w0_core x (List.mem_toFinset.mp hx)

theorem w0_lt_u : W0v < A000041.E39.u 234 := by
  rw [A000041.E39.u_def, ← w0_eq]
  have := A000041.Rama.a_strictMono (i := 8208) (j := 35 * 234 + 19) (by norm_num) (by norm_num)
  omega

end A000041.F0
#print axioms A000041.F0.core_lt
#print axioms A000041.F0.w0_lt_u
