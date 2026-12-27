module

public import Erdos699.EightEarlyFlip

/-!
# A factorial comparison for the binomial term in an odd-seed row
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Flip
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1000000000

def chooseFast (a b : ℕ) : ℕ :=
  if b ≤ a then a.factorial / (b.factorial*(a-b).factorial) else 0

theorem chooseFast_eq (a b : ℕ) : chooseFast a b = a.choose b := by
  unfold chooseFast
  split
  next h =>
    have hh := Nat.choose_mul_factorial_mul_factorial h
    rw [mul_assoc] at hh
    rw [← hh,Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))]
  next h =>
    rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

def Quick (s : OddSeed) (u : CostRow) (Y m l k v : ℕ) : Prop :=
  0 < m ∧ m ≤ l ∧ l ≤ 8*m ∧ 0 < v ∧ 6*v+1 ≤ k ∧ k = l+v ∧
  s.good ∧ 0 < s.t ∧ (Y:ℤ) = s.y^2 ∧ 1 < Y ∧ Y ≤ 2401 ∧
  u.a = s.a ∧ u.b = s.b ∧ u.c = 2 ∧
  u.x = s.e*(2*(m-v)) ∧ u.y = s.f*(m+k) ∧ u.z = s.g*(m+k) ∧
  v ≤ m ∧
  u.H * ((m+l)^(m+l) * (Y*l)^m * (Y+1)^(m+k)) ≤
    u.J * (l^(m+l) * m^m * Y^(m+k)) ∧
  Y^(m+l) * (Y+2)^(m+k) ≤ u.J * (Y^(m+k) * chooseFast (k-1) v)

instance (s : OddSeed) (u : CostRow) (Y m l k v : ℕ) :
    Decidable (Quick s u Y m l k v) := by unfold Quick; infer_instance

theorem readyFast {s : OddSeed} {u : CostRow} {Y m l k v : ℕ}
    (hj : 0 < u.J) (hu : Quick s u Y m l k v) : u.ready := by
  unfold Quick at hu
  rw [chooseFast_eq] at hu
  exact ready (s:=s) (Y:=Y) (m:=m) (l:=l) (k:=k) (v:=v) hj hu

end Erdos699.Peaks.Eight.AP.Flip
