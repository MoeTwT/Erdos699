module

public import Erdos699.EightQuintFactorCore
public import Erdos699.EightQuintIndices
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Tactic.Ring

/-! # The linear X coefficient after translation to a point -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false
set_option maxHeartbeats 1000000

private def dx (P : Biv) (x y : ℤ) :=
  (shiftAt ![x,y] P).coeff (expPair 1 0)

private theorem dx_mul_x (P : Biv) (x y : ℤ) :
    dx (P * X 0) x y = eval ![x,y] P + x * dx P x y := by
  have h0 : shiftAt ![x,y] (X 0) = X 0 + C x := aeval_X _ _
  have he : expPair 1 0 = Finsupp.single 0 1 := by
    ext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp
  unfold dx
  rw [map_mul,h0,mul_add,mul_comm _ (C x),AddMonoidAlgebra.coeff_add,add_apply,
    coeff_C_mul, coeff_mul_X', ite_eq_left (by simp),he,tsub_self,shiftAt_constant]

private theorem dx_mul_y (P : Biv) (x y : ℤ) :
    dx (P * X 1) x y = y * dx P x y := by
  have h1 : shiftAt ![x,y] (X 1) = X 1 + C y := aeval_X _ _
  unfold dx
  rw [map_mul,h1,mul_add,mul_comm _ (C y),AddMonoidAlgebra.coeff_add,add_apply,
    coeff_C_mul,coeff_mul_X',ite_eq_right (by simp),zero_add]

private theorem dx_pow (z x y : ℤ) (a : ℕ) :
    dx (C z * X 0 ^ a) x y = z * a * x^(a-1) := by
  induction a with
  | zero =>
    have h : expPair 1 0 ≠ 0 := fun e => by
      have := congrArg (fun d : Exp2 => d 0) e
      simp at this
    have hC : shiftAt ![x,y] (C z) = C z := aeval_C _ _
    rw [pow_zero,mul_one,dx,hC,coeff_C_of_ne_zero h]
    simp
  | succ a ih =>
    rw [pow_succ,← mul_assoc,dx_mul_x,ih,map_mul,eval_C,map_pow,eval_X,
      Matrix.cons_val_zero,Nat.succ_sub_one,Nat.cast_succ]
    cases a with
    | zero => simp
    | succ a =>
      rw [Nat.succ_sub_one,pow_succ]
      ring

private theorem dx_monomial (z x y : ℤ) (a b : ℕ) :
    dx (C z * X 0 ^ a * X 1 ^ b) x y = z * a * x^(a-1) * y^b := by
  induction b with
  | zero => rw [pow_zero,mul_one,pow_zero,mul_one,dx_pow]
  | succ b ih =>
    rw [pow_succ,← mul_assoc,dx_mul_y,ih,pow_succ]
    ring

theorem shift_x_sum (F : Biv) (x y : ℤ) :
    (shiftAt ![x,y] F).coeff (expPair 1 0) =
      ∑ d ∈ F.support, F.coeff d * (d 0 : ℤ) * x^(d 0 - 1) * y^(d 1) := by
  conv_lhs => rw [as_sum F,map_sum,MvPolynomial.coeff_sum]
  apply sum_congr rfl
  intro d _
  rw [monomial_fin_two]
  exact dx_monomial _ _ _ _ _

end Erdos699.Peaks.Eight.Quint
