module

public import Erdos699.SevenFourCoefficients
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Two evaluations of the same Padé polynomial

The factor 1 + 4X takes the value 81 at X = 20. Its root gives a
nonzero test for the determinant of adjacent approximants.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Seven.Four
open Polynomial Finset

def line : ℚ[X] := 1 + C 4 * X

def F (a b : ℚ) (l : ℕ) : ℚ[X] :=
  ∑ i ∈ range (l+1), C (Ring.choose a i * Ring.choose b (l-i)) * line^i

theorem line_degree : line.natDegree ≤ 1 := by
  rw [line, natDegree_one_add]
  exact (natDegree_mul_le.trans (by simp))

theorem F_degree (a b : ℚ) (l : ℕ) : (F a b l).natDegree ≤ l := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add, natDegree_pow]
  exact (Nat.mul_le_mul_left _ line_degree).trans (by have := mem_range.mp hi; omega)

theorem F_eval (a b x : ℚ) (l : ℕ) :
    (F a b l).eval x = ∑ i ∈ range (l+1),
      Ring.choose a i * (1 + 4*x)^i * Ring.choose b (l-i) := by
  simp only [F, eval_finsetSum, eval_mul, eval_C, eval_pow, line, eval_add, eval_one, eval_X]
  exact sum_congr rfl fun i _ => by ring

theorem F_formula (a b : ℚ) (l : ℕ) :
    F a b l = ∑ j ∈ range (l+1), C (Ring.choose a j * 4^j *
      Ring.choose (a+b-j) (l-j)) * X^j := by
  apply Polynomial.funext
  intro x
  rw [F_eval, ← translate, eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_pow]
  ring

theorem F_coeff (a b : ℚ) (l r : ℕ) :
    (F a b l).coeff r = if r ≤ l then
      Ring.choose a r * 4^r * Ring.choose (a+b-r) (l-r) else 0 := by
  rw [F_formula, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, mem_range, Nat.lt_succ_iff]

theorem half_sum (A B : ℕ) : half A + half B = ((A+B+1 : ℕ) : ℚ) := by
  unfold half
  push_cast
  ring

theorem P_eval {A B m : ℕ} (hl : m ≤ A+B+1) :
    (F (half A) (half B) m).eval 20 = P A B m := by
  rw [F_eval, P_eq hl, show (1:ℚ)+4*20=81 by norm_num]

theorem Q_eval {A k : ℕ} (hk : k ≤ A) (B : ℕ) :
    (9:ℚ)^(2*A+1-2*k) * (F (half B) (half A) k).eval 20 = Q A B k := by
  rw [F_eval, show (1:ℚ)+4*20=81 by norm_num, mul_sum, Q]
  rw [← sum_range_reflect (fun i => (9:ℚ)^(2*A+1-2*k) *
    (Ring.choose (half B) i * 81^i * Ring.choose (half A) (k-i))) (k+1)]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [show k+1-1-i = k-i by omega, show k-(k-i) = i by omega,
    show (81:ℚ) = 9^2 by norm_num, ← pow_mul,
    show 2*A+1-2*i = 2*A+1-2*k + 2*(k-i) by omega, pow_add]
  ring

theorem half_ne (A j : ℕ) : Ring.choose (half A) j ≠ 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Ring.choose_smul_choose (half A) (Nat.le_succ j)
    rw [nsmul_eq_mul, show j.succ-j = 1 by omega, Ring.choose_one_right] at h
    have hne : half A - j ≠ 0 := by
      intro he
      have hq : (2:ℚ)*A+1 = 2*j := by unfold half at he; linarith
      have hn : 2*A+1 = 2*j := by exact_mod_cast hq
      omega
    intro he
    rw [he, mul_zero] at h
    exact mul_ne_zero ih hne h.symm

theorem F_root (a b : ℚ) (l : ℕ) :
    (F a b l).eval (-1/4) = Ring.choose b l := by
  rw [F_eval, show (1:ℚ)+4*(-1/4)=0 by norm_num, sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro i _ hi
    simp [zero_pow hi]

end Erdos699.Seven.Four
