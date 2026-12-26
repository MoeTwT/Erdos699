module

public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified comparisons of large powers

Each squaring is rounded outwards after the leading 65 bits. Keeping the
binary exponent separately bounds the size of the intermediate data.
Only integer comparisons are used in the certificates.
-/

@[expose] public section
namespace Erdos699.Seven.Bits

def trim (up x : ℕ) : ℕ × ℕ :=
  let s := x.log2 - 64
  (x / 2^s + if s = 0 then 0 else up, s)

def square (up : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  let t := trim up (v.1^2)
  (t.1, t.2 + v.2*2)

def steps (up x : ℕ) : ℕ → ℕ × ℕ
  | 0 => trim up x
  | k+1 => square up (steps up x k)

def value (v : ℕ × ℕ) := v.1 * 2^v.2

private theorem trim_lo (x : ℕ) : value (trim 0 x) ≤ x := by
  simp only [value, trim, ite_self, Nat.add_zero]
  exact Nat.div_mul_le_self _ _

private theorem trim_hi (x : ℕ) : x ≤ value (trim 1 x) := by
  simp only [value, trim]
  split
  · rename_i he
    rw [he]
    simp
  exact le_of_lt ((Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _))

private theorem square_value (u : ℕ) (v : ℕ × ℕ) :
    value (square u v) = value (trim u (v.1^2)) * (2^v.2)^2 := by
  simp only [value, square, pow_add, pow_mul, mul_assoc]

private theorem steps_lo (x k : ℕ) : value (steps 0 x k) ≤ x^(2^k) := by
  induction k with
  | zero => simpa only [steps, pow_zero, pow_one] using trim_lo x
  | succ k ih =>
    rw [steps, square_value, pow_succ 2 k, pow_mul x]
    apply le_trans _ (Nat.pow_le_pow_left ih 2)
    simp only [value, mul_pow]
    exact Nat.mul_le_mul_right _ (trim_lo _)

private theorem steps_hi (x k : ℕ) : x^(2^k) ≤ value (steps 1 x k) := by
  induction k with
  | zero => simpa only [steps, pow_zero, pow_one] using trim_hi x
  | succ k ih =>
    rw [steps, square_value, pow_succ 2 k, pow_mul x]
    apply le_trans (Nat.pow_le_pow_left ih 2)
    simp only [value, mul_pow]
    exact Nat.mul_le_mul_right _ (trim_hi _)

def lo (x : ℕ) :=
  let v := steps 0 x 28
  v.1.log2 + v.2

def hi (x : ℕ) :=
  let v := steps 1 x 28
  v.1.log2 + 1 + v.2

def valid (x : ℕ) := 0 < (steps 0 x 28).1

instance (x : ℕ) : Decidable (valid x) := by unfold valid; infer_instance

theorem lower {x : ℕ} (h : valid x) : 2^lo x ≤ x^(2^28) := by
  apply le_trans _ (steps_lo x 28)
  unfold lo
  dsimp only [value]
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.log2_self_le (Nat.ne_of_gt h))

theorem upper (x : ℕ) : x^(2^28) ≤ 2^hi x := by
  apply le_trans (steps_hi x 28)
  unfold hi
  dsimp only [value]
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.lt_log2_self.le)

def test (x a y b : ℕ) : Prop := valid y ∧ hi x * a ≤ lo y * b

instance (x a y b : ℕ) : Decidable (test x a y b) := by unfold test; infer_instance


private theorem compare_aux {q x a y b i j : ℕ} (hq : q ≠ 0)
    (hx : x^q ≤ 2^i) (hy : 2^j ≤ y^q) (h : i*a ≤ j*b) : x^a ≤ y^b := by
  apply (Nat.pow_le_pow_iff_left hq).mp
  rw [← pow_mul, Nat.mul_comm a, pow_mul, ← pow_mul y, Nat.mul_comm b, pow_mul y]
  apply (Nat.pow_le_pow_left hx a).trans
  apply le_trans _ (Nat.pow_le_pow_left hy b)
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) h

set_option exponentiation.threshold 300000000 in
theorem le_of_test {x a y b : ℕ} (h : test x a y b) : x^a ≤ y^b :=
  compare_aux (by positivity : (2:ℕ)^28 ≠ 0) (upper x) (lower h.1) h.2

def product (x a y b z c w d : ℕ) : Prop :=
  valid z ∧ valid w ∧ hi x * a + hi y * b ≤ lo z * c + lo w * d

instance (x a y b z c w d : ℕ) : Decidable (product x a y b z c w d) := by
  unfold product
  infer_instance

private theorem compare_product {q x a y b z c w d i j k l : ℕ} (hq : q ≠ 0)
    (hx : x^q ≤ 2^i) (hy : y^q ≤ 2^j) (hz : 2^k ≤ z^q) (hw : 2^l ≤ w^q)
    (h : i*a + j*b ≤ k*c + l*d) : x^a*y^b ≤ z^c*w^d := by
  apply (Nat.pow_le_pow_iff_left hq).mp
  rw [mul_pow, mul_pow, ← pow_mul x, ← pow_mul y, ← pow_mul z, ← pow_mul w,
    Nat.mul_comm a, Nat.mul_comm b, Nat.mul_comm c, Nat.mul_comm d,
    pow_mul x, pow_mul y, pow_mul z, pow_mul w]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left hx a) (Nat.pow_le_pow_left hy b)).trans
  apply le_trans _ (Nat.mul_le_mul (Nat.pow_le_pow_left hz c) (Nat.pow_le_pow_left hw d))
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) h

set_option exponentiation.threshold 300000000 in
theorem le_of_product {x a y b z c w d : ℕ} (h : product x a y b z c w d) :
    x^a*y^b ≤ z^c*w^d :=
  compare_product (by positivity : (2:ℕ)^28 ≠ 0) (upper x) (upper y)
    (lower h.1) (lower h.2.1) h.2.2

end Erdos699.Seven.Bits
