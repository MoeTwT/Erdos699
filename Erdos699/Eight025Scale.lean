module

public import Mathlib.Algebra.Order.Ring.Nat

/-!
# Scaling a weighted inequality without evaluating the large powers
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Residual

set_option Elab.async false
set_option exponentiation.threshold 1000000000

private theorem scale_constant {n x h e : ℕ} (hn : x^h ≤ n) (hx : 0 < x)
    (hh : e*1000000 ≤ h*12) : (x^e)^1000000 ≤ n^12 := by
  apply le_trans _ (Nat.pow_le_pow_left hn 12)
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right hx hh

theorem joint_scale {n X W P x e a L z : ℕ} (h0 : 1 < n)
    (hw : 0 < W) (h : n^357 * W ≤ x^e * X^87 * P)
    (hn : x^a ≤ n) (hx : 0 < x) (he : e*1000000 ≤ a*12) (hb : P^1000000 ≤ n^z)
    (huv : L + (12+z) < 357*1000000) :
    n^L * W^1000000 < X^87000000 := by
  have hc := scale_constant hn hx he
  have hr := Nat.pow_le_pow_left h 1000000
  rw [mul_pow,← pow_mul,mul_pow,mul_pow,← pow_mul X] at hr
  apply Nat.lt_of_mul_lt_mul_right (a:=n^(12+z))
  calc
    _ = n^(L+(12+z)) * W ^ 1000000 := by
      rw [pow_add n L (12+z), Nat.mul_right_comm]
    _ < n^(357*1000000) * W ^ 1000000 :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right h0 huv) (pow_pos hw _)
    _ ≤ _ := hr
    _ ≤ n^12 * X^(87*1000000) * n^z :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) hb
    _ = _ := by rw [pow_add, Nat.mul_comm (n^12), Nat.mul_assoc]

end Erdos699.Peaks.Eight.Residual
