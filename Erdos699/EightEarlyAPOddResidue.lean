module

public import Erdos699.EightEarlyAPFactor

/-!
# Residue criterion for a variable half-integer parameter
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
set_option Elab.async false
set_option maxHeartbeats 1800000

def shifted (x y z Q : ℕ) : ℕ :=
  if x/Q + y/Q + (x+y+z)/Q + (2*z)/Q + 2 ≤ (2*(x+y+z))/Q + z/Q then 1 else 0

private theorem twice {Q : ℕ} (hq : 0 < Q) (n : ℕ) :
    Q*(2*n/Q) ≤ 2*n ∧ 2*n < Q*(2*n/Q)+Q ∧ Q*(n/Q) ≤ n ∧ n < Q*(n/Q)+Q := by
  have h := Nat.mod_add_div n Q
  have h' := Nat.mod_add_div (2*n) Q
  have u := Nat.mod_lt n hq
  have v := Nat.mod_lt (2*n) hq
  omega

private theorem centered {Q : ℕ} (hq : 0 < Q) (n : ℕ) :
    Q*(n/Q) ≤ Q*(2*n/Q) ∧
      Q*(2*n/Q) - Q*(n/Q) ≤ n + Q/2 ∧ n ≤ Q*(2*n/Q) - Q*(n/Q) + Q/2 := by
  have h := twice hq n
  have hlo : 2*(n/Q) ≤ 2*n/Q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    rw [Nat.mul_assoc,Nat.mul_comm (n/Q)]
    omega
  have hhi : 2*n/Q ≤ 2*(n/Q)+1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    rw [Nat.succ_mul (2*(n/Q)+1) Q,Nat.add_mul (2*(n/Q)) 1 Q,Nat.mul_assoc,Nat.mul_comm (n/Q),Nat.one_mul]
    omega
  have hlow := Nat.mul_le_mul_left Q hlo
  have hhigh := Nat.mul_le_mul_left Q hhi
  rw [mul_left_comm Q] at hlow
  rw [Nat.mul_add Q,mul_left_comm Q,Nat.mul_one] at hhigh
  by_cases hle : 2*n/Q ≤ 2*(n/Q)
  · have := Nat.mul_le_mul_left Q hle
    rw [mul_left_comm Q] at this
    omega
  · have := Nat.mul_le_mul_left Q (Nat.succ_le_of_lt (lt_of_not_ge hle))
    rw [Nat.mul_succ,mul_left_comm Q] at this
    omega

theorem odd_residue {x y z Q i : ℕ} (hQ : 1 < Q) (hod : Q%2=1) (hz : 0 < z)
    (hc : shifted x y z Q = 1) (hn : ¬Q ∣ x+1)
    (hi : i = x ∨ i = x+1 ∨ i = y ∨ i+1 = y) :
    ∃ j l : ℕ, (∃ c, 2*j+1=Q*c) ∧ (∃ c, 2*l+1=Q*c) ∧ 1 ≤ j ∧ j ≤ x+y+z ∧
      z ≤ l ∧ x+y+z-j+(l-z) < i%Q := by
  have hp : 0 < Q := by omega
  have hA := centered hp (x+y+z)
  have hZ := centered hp z
  have h := Nat.mul_le_mul_left Q (show
      x/Q + y/Q + (x+y+z)/Q + (2*z)/Q + 2 ≤ (2*(x+y+z))/Q + z/Q by
    unfold shifted at hc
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
  let a := (2*(x+y+z))/Q - (x+y+z)/Q
  let b := (2*z)/Q - z/Q
  have ha : Q*a = Q*(2*(x+y+z)/Q)-Q*((x+y+z)/Q) := Nat.mul_sub _ _ _
  have hb : Q*b = Q*(2*z/Q)-Q*(z/Q) := Nat.mul_sub _ _ _
  let j := Q*a-(Q+1)/2
  let l := Q*b+Q/2
  have hmod : i%Q = x%Q ∨ i%Q = x%Q+1 ∨ i%Q = y%Q ∨ i%Q = y%Q-1 := by
    rcases hi with rfl|rfl|rfl|hi
    · exact Or.inl rfl
    · rw [Nat.add_mod,Nat.mod_eq_of_lt hQ,Nat.mod_eq_of_lt hnx]
      omega
    · exact Or.inr (Or.inr (Or.inl rfl))
    · have h0 : i = y%Q-1+Q*(y/Q) := by omega
      rw [h0,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show y%Q-1 < Q by omega)]
      omega
  refine ⟨j,l,⟨2*a-1,?_⟩,⟨2*b+1,?_⟩,?_,?_,?_,?_⟩
  · unfold j
    rw [Nat.mul_sub Q (2*a) 1,mul_left_comm Q,Nat.mul_one]
    omega
  · unfold l
    rw [Nat.mul_add Q,mul_left_comm Q,Nat.mul_one]
    omega
  all_goals
    simp only [j,l]
    omega

end Erdos699.Peaks.Eight.AP.Interval
