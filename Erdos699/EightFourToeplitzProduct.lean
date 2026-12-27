module

public import Erdos699.EightFourToeplitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The exact product for binomial Toeplitz determinants
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Toeplitz
open Matrix Finset
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 1500000

def term (K : Type*) [Field K] (m n j : ℕ) : K :=
  (j.factorial:K) * (m+n+j).factorial / (((m+j).factorial:K) * (n+j).factorial)

private theorem first (m n : ℕ) : term K m n 0 = ((m+n).choose m : K) := by
  have hm : (m.factorial:K) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero m)
  have hn : (n.factorial:K) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
  rw [Nat.add_sub_cancel_left] at h
  simp only [term,Nat.factorial_zero,Nat.cast_one,Nat.add_zero,one_mul]
  apply (div_eq_iff (mul_ne_zero hm hn)).mpr
  rw [← mul_assoc]
  exact_mod_cast h.symm

private theorem shift (m n j : ℕ) :
    ((m:K)+j+1) * term K m n (j+1) = ((j:K)+1) * term K m (n+1) j := by
  have hm : ((m:K)+j+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (m+j))
  unfold term
  rw [show m+n+(j+1) = m+(n+1)+j by omega, show n+(j+1) = n+1+j by omega,
    show m+(j+1) = m+j+1 by omega, Nat.factorial_succ (m+j), Nat.factorial_succ j]
  push_cast
  field_simp

theorem product (m n l : ℕ) :
    (binomial K (m+n) m l).det = ∏ j : Fin l, term K m n j.val := by
  induction l generalizing n with
  | zero => simp
  | succ l ih =>
    have hn : (∏ i : Fin l, ((m:K)+i.val+1)) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro i _
      exact_mod_cast (Nat.succ_ne_zero (m+i.val))
    apply mul_left_cancel₀ hn
    rw [recurrence, Nat.add_assoc, ih (n+1), Fin.prod_univ_succ, Fin.val_zero, first]
    rw [mul_left_comm _ (((m+n).choose m):K), ← prod_mul_distrib, ← prod_mul_distrib]
    exact congrArg (_ * ·) (prod_congr rfl fun i _ => (shift m n i.val).symm)

end Erdos699.Peaks.Eight.FourPoint.Toeplitz
