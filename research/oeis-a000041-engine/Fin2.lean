import Fin1Mod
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
