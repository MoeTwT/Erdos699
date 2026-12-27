module
import all Erdos699.EightEarlyAPOddResidue

public import Erdos699.EightEarlyAPFactor

/-!
# Residue criterion for a variable half-integer parameter
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval.Reverse
set_option Elab.async false
set_option maxHeartbeats 1800000

def reverse (x y z Q : ℕ) : ℕ :=
  if x/Q + y/Q + (x+y-z)/Q + z/Q + 2 ≤ (2*(x+y-z))/Q + (2*z)/Q then 1 else 0

theorem residue {x y z Q i : ℕ} (hQ : 1 < Q) (hod : Q%2=1) (hz : 0 < z) (hzy : z ≤ y)
    (hc : reverse x y z Q = 1) (hn : ¬Q ∣ x+1)
    (hi : i = x ∨ i = x+1 ∨ i = y ∨ i+1 = y) :
    ∃ j l : ℕ, (∃ a, x+y-z+(Q+1)/2=Q*a+j) ∧
      (∃ b, z-1+(Q+1)/2=Q*b+l) ∧ j+l < i%Q := by
  have hp : 0 < Q := by omega
  have hA := centered hp (x+y-z)
  have hZ := centered hp z
  have h := Nat.mul_le_mul_left Q (show
      x/Q + y/Q + (x+y-z)/Q + z/Q + 2 ≤ (2*(x+y-z))/Q + (2*z)/Q by
    unfold reverse at hc
    split at hc
    · assumption
    · contradiction)
  simp only [Nat.mul_add Q] at h
  have dx := Nat.mod_add_div x Q
  have dy := Nat.mod_add_div y Q
  have mx := Nat.mod_lt x hp
  have my := Nat.mod_lt y hp
  have hnx : x%Q+1 < Q := by
    by_contra! h'
    apply hn
    exact ⟨x/Q+1,by rw [Nat.mul_add,Nat.mul_one];omega⟩
  have hy : 0 < y%Q := by omega
  let a := (2*(x+y-z))/Q - (x+y-z)/Q
  let b := (2*z)/Q - z/Q
  have ha : Q*a = Q*(2*(x+y-z)/Q)-Q*((x+y-z)/Q) := Nat.mul_sub _ _ _
  have hb : Q*b = Q*(2*z/Q)-Q*(z/Q) := Nat.mul_sub _ _ _
  let j := x+y-z+(Q+1)/2-Q*a
  let l := z-1+(Q+1)/2-Q*b
  have hmod : i%Q = x%Q ∨ i%Q = x%Q+1 ∨ i%Q = y%Q ∨ i%Q = y%Q-1 := by
    rcases hi with rfl|rfl|rfl|hi
    · exact Or.inl rfl
    · rw [Nat.add_mod,Nat.mod_eq_of_lt hQ,Nat.mod_eq_of_lt hnx]
      omega
    · exact Or.inr (Or.inr (Or.inl rfl))
    · have h0 : i = y%Q-1+Q*(y/Q) := by omega
      rw [h0,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show y%Q-1 < Q by omega)]
      omega
  refine ⟨j,l,⟨a,?_⟩,⟨b,?_⟩,?_⟩
  all_goals simp only [j,l]; omega

end Erdos699.Peaks.Eight.AP.Interval.Reverse
