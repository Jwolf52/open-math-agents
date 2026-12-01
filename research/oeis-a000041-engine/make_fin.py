N=87500
p=[1]+[0]*N; pent=[];j=1
while j*(3*j-1)//2<=N:
    e=1 if j%2 else -1; pent+=[(j*(3*j-1)//2,e),(j*(3*j+1)//2,e)]; j+=1
for n in range(1,N+1):
    s=0
    for g,e in pent:
        if g>n: break
        if e>0: s+=p[n-g]
        else: s-=p[n-g]
    p[n]=s
print('bits',p[N-1].bit_length())
vals=[p[35*m+19]+2 for m in range(234,2500)]
print(len(vals))
open('Fin1.lean','w').write('''import PT2Mod

/-! The upper weights a (35*m+19) + 2 for m from 234 to 2499, certified by one packed inverse. -/
namespace A000041.Fin1
open A000041.PT

def N : ℕ := 87500
def b : ℕ := 1200
def J : ℕ := 241

def newton (q m1 : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => force (newton q m1 k) fun y => force ((q * y) &&& m1) fun t => (y * (3 + m1 - t)) &&& m1

def Y : ℕ := force ((2 ^ b) ^ N - 1) fun m1 =>
  force ((qposS b J + 1 <<< (b * (pp J + 1)) - qnegS b J) &&& m1) fun q => newton q m1 17

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => f k && allBelow f k

theorem allBelow_iff (f : ℕ → Bool) (n : ℕ) (h : allBelow f n = true) : ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl
    · exact ih h.2 k h'
    · exact h.1

noncomputable def values : List ℕ := [
  '''+',\n  '.join(map(str,vals))+''']

def ok (y : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | m, v :: t => Nat.beq ((y >>> (b * (35 * m + 19))) % 2 ^ b + 2) v && ok y (m + 1) t

noncomputable def run : Bool := force Y fun y => force ((2 ^ b) ^ N) fun x =>
  decide (y < x) && Nat.beq (y * qposS b J % x) ((y * qnegS b J + 1) % x) &&
  allBelow (fun c => decide ((y >>> (b * (c * 100))) % 2 ^ b < 2 ^ (b - 100))) 875 &&
  ok y 234 values

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem run_true : run = true := by decide +kernel

theorem ok_get (y : ℕ) (l : List ℕ) : ∀ m, ok y m l = true → ∀ i (hi : i < l.length),
    (y >>> (b * (35 * (m + i) + 19))) % 2 ^ b + 2 = l[i] := by
  induction l with
  | nil => intro m _ i hi; simp at hi
  | cons v t ih =>
    intro m h i hi
    simp only [ok, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using Nat.eq_of_beq_eq_true h.1
    · have := ih (m + 1) h.2 i (by simpa using hi)
      rw [show m + 1 + i = m + (i + 1) by omega] at this
      simpa using this

set_option maxRecDepth 1000000 in
theorem len : values.length = 2266 := by decide +kernel

theorem lt_aux (i : ℕ) (h : i < 2266) : 35 * (234 + i) + 19 < 87500 := by omega
theorem c_aux (c : ℕ) (h : c * 100 < 87500) : c < 875 := by omega

theorem value_eq (i : ℕ) (hi : i < values.length) :
    OMA.S_oeis_a000041.a (35 * (234 + i) + 19) + 2 = values[i] := by
  have h := run_true
  unfold run at h
  rw [force_eq, force_eq] at h
  generalize Y = y at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e : ∀ n, y / (2 ^ b) ^ n % 2 ^ b = (y >>> (b * n)) % 2 ^ b := by
    intro n; rw [Nat.shiftRight_eq_div_pow, pow_mul]
  have inv := Nat.eq_of_beq_eq_true h2
  rw [qposS_eq, qnegS_eq] at inv
  have cert := certified_sparse b N J y 100 (by decide) (by decide) (by decide +kernel)
    (of_decide_eq_true h1) inv
    (fun c hc => by
      rw [e]
      exact of_decide_eq_true (allBelow_iff _ 875 h3 c (c_aux c hc)))
  rw [cert _ (lt_aux i (len ▸ hi)), e]
  exact ok_get y values 234 h4 i hi

end A000041.Fin1
#print axioms A000041.Fin1.value_eq
''')
open('Fin2.lean','w').write('''import Fin1Mod
import CoreCert

namespace A000041.Fin2
open A000041.Fin1

def pairsOK : List ℕ → Bool
  | [] => true
  | v :: t => t.all (fun w => Nat.ble 1 (w % v)) && pairsOK t

noncomputable def coreOK : Bool := A000041.Core.values.all fun z => values.all fun w => Nat.ble 1 (w % z)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem pairs_true : pairsOK values = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem core_true : coreOK = true := by decide +kernel

theorem ndvd {v w : ℕ} (h : Nat.ble 1 (w % v) = true) : ¬ v ∣ w := by
  intro d
  have := Nat.le_of_ble_eq_true h
  rw [Nat.mod_eq_zero_of_dvd d] at this
  omega

theorem pairs_get (l : List ℕ) (h : pairsOK l = true) : ∀ i k (hk : k < l.length) (hik : i < k),
    ¬ l[i] ∣ l[k] := by
  induction l with
  | nil => intro i k hk; simp at hk
  | cons v t ih =>
    simp only [pairsOK, Bool.and_eq_true, List.all_eq_true] at h
    intro i k hk hik
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk' : k < t.length := by simpa using hk
    rcases i with _ | i
    · simpa using ndvd (h.1 t[k] (List.getElem_mem hk'))
    · simpa using ih h.2 i k hk' (by omega)

theorem pairs {i k : ℕ} (hk : k < values.length) (hik : i < k) : ¬ values[i] ∣ values[k] :=
  pairs_get values pairs_true i k hk hik

theorem core {i : ℕ} (hi : i < values.length) : ∀ z ∈ A000041.Core.Z, ¬ z ∣ values[i] := by
  intro z hz
  have h := core_true
  simp only [coreOK, List.all_eq_true] at h
  exact ndvd (h z (List.mem_toFinset.mp hz) _ (List.getElem_mem hi))

end A000041.Fin2
#print axioms A000041.Fin2.pairs
#print axioms A000041.Fin2.core
''')
