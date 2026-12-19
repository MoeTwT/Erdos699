module

public import Mathlib

/-!
# Symmetric Padé identity over the integers

For `A = B + D` an identity for three degree-k polynomials gives
`A^(2k+1) P - B^(2k+1) Q = (-1)^k D^(2k+1) E`.
Here the homogeneous forms are proved by two Pascal recurrences on
multichoose coefficients. The sign can be selected by the parity of k.

Compare Bennett, Filaseta and Trifonov, *On the factorization of consecutive
integers*, §3, especially (3.4). The proof below does not use integration.
-/

@[expose] public section

namespace Erdos699.Pade
open Finset

def R : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, _, _ => 0
  | a+1, b, c, X, Y => ∑ z ∈ antidiagonal a,
      (b.multichoose z.1 : ℤ) * c.multichoose z.2 * Y^z.1 * X^z.2

private theorem R0 (b c : ℕ) (X Y : ℤ) : R 0 b c X Y = 0 := rfl

private theorem Rb0 (a c : ℕ) (X Y : ℤ) :
    R (a+1) 0 c X Y = (c.multichoose a : ℤ) * X^a := by
  cases a with
  | zero => simp [R]
  | succ a => simp [R, Finset.Nat.sum_antidiagonal_succ]

private theorem Rc0 (a b : ℕ) (X Y : ℤ) :
    R (a+1) b 0 X Y = (b.multichoose a : ℤ) * Y^a := by
  cases a with
  | zero => simp [R]
  | succ a => simp [R, Finset.Nat.sum_antidiagonal_succ']

private theorem Rb (a b c : ℕ) (X Y : ℤ) :
    R (a+1) (b+1) c X Y = R (a+1) b c X Y + Y * R a (b+1) c X Y := by
  cases a with
  | zero => simp [R]
  | succ a =>
    simp only [R, Finset.Nat.sum_antidiagonal_succ, Nat.multichoose_zero_right,
      Nat.multichoose_succ_succ, Nat.cast_add, add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro z _
    rw [pow_succ]
    ring

private theorem Rc (a b c : ℕ) (X Y : ℤ) :
    R (a+1) b (c+1) X Y = R (a+1) b c X Y + X * R a b (c+1) X Y := by
  cases a with
  | zero => simp [R]
  | succ a =>
    simp only [R, Finset.Nat.sum_antidiagonal_succ', Nat.multichoose_zero_right,
      Nat.multichoose_succ_succ, Nat.cast_add, add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro z _
    rw [pow_succ]
    ring

private theorem multi_swap (a b : ℕ) :
    (b+1).multichoose a = (a+1).multichoose b := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq, show b+1+a-1 = a+b by omega,
    show a+1+b-1 = a+b by omega]
  exact Nat.choose_symm_of_eq_add rfl

private def Z (a b c : ℕ) (A B D : ℤ) : ℤ :=
  (-1)^(b+1) * D^(b+c) * R a (b+1) c B A +
    A^(a+c-1) * R (b+1) a c B (-D) - B^(a+b) * R c a (b+1) A D

private theorem Za (b c : ℕ) (A B D : ℤ) : Z 0 b (c+1) A B D = 0 := by
  rw [Z, R0, Rb0, Rb0, multi_swap b c, Nat.zero_add, Nat.zero_add, Nat.add_sub_cancel]
  ring

private theorem Zc (a b : ℕ) (A B D : ℤ) : Z (a+1) b 0 A B D = 0 := by
  rw [Z, R0, Rc0, Rc0, multi_swap a b, show a+1+0-1 = a by omega,
    show b+0 = b by omega, show (-D)^b = (-1)^b * D^b by rw [← mul_pow]; simp]
  ring

private theorem step (a b c : ℕ) {A B D : ℤ} (h : A = B+D) :
    Z (a+1) b (c+1) A B D = B * Z a b (c+1) A B D + D * Z (a+1) b c A B D := by
  have hmid : A * R (b+1) (a+1) (c+1) B (-D) =
      B * R (b+1) a (c+1) B (-D) + D * R (b+1) (a+1) c B (-D) := by
    rw [h]
    linear_combination B * Rb b a (c+1) B (-D) + D * Rc b (a+1) c B (-D)
  unfold Z
  rw [show a+1+(c+1)-1 = a+c+1 by omega, show a+(c+1)-1 = a+c by omega,
    show a+1+c-1 = a+c by omega, show b+(c+1) = b+c+1 by omega,
    show a+1+b = a+b+1 by omega, pow_succ A (a+c), pow_succ D (b+c), pow_succ B (a+b),
    Rc a (b+1) c B A, Rb c a (b+1) A D]
  linear_combination A^(a+c) * hmid

private theorem all_zero (a b c : ℕ) {A B D : ℤ} (h : A = B+D) :
    Z (a+1) b (c+1) A B D = 0 := by
  induction a generalizing c with
  | zero =>
    induction c with
    | zero => rw [step 0 b 0 h, Za, Zc]; ring
    | succ c ih => rw [step 0 b (c+1) h, Za, ih]; ring
  | succ a ih =>
    induction c with
    | zero => rw [step (a+1) b 0 h, ih, Zc]; ring
    | succ c ihc => rw [step (a+1) b (c+1) h, ih, ihc]; ring

/-- A homogeneous form with positive binomial coefficients. -/
def form (k : ℕ) (X Y : ℤ) : ℤ := R (k+1) (k+1) (k+1) X Y

theorem identity (k : ℕ) {A B D : ℤ} (h : A = B+D) :
    A^(2*k+1) * form k B (-D) - B^(2*k+1) * form k A D =
      (-1)^k * D^(2*k+1) * form k B A := by
  have hz := all_zero k k k h
  unfold Z at hz
  rw [show k+(k+1) = 2*k+1 by omega, show k+1+(k+1)-1 = 2*k+1 by omega,
    show k+1+k = 2*k+1 by omega, pow_succ (-1 : ℤ)] at hz
  unfold form
  linear_combination hz

private theorem total (a b c : ℕ) :
    R (a+1) b c 1 1 = ((b+c).multichoose a : ℤ) := by
  induction a generalizing b with
  | zero => simp [R]
  | succ a ih =>
    induction b with
    | zero => rw [Rb0]; simp
    | succ b ib =>
      rw [Rb, ib, ih, show b+1+c = b+c+1 by omega, Nat.multichoose_succ_succ]
      push_cast
      ring

theorem form_pos (k : ℕ) {X Y : ℤ} (hx : 0 < X) (hy : 0 < Y) : 0 < form k X Y := by
  unfold form
  rw [R]
  apply sum_pos
  · intro z _
    have ha : 0 < (k+1).multichoose z.1 := by
      rw [Nat.multichoose_eq]
      exact Nat.choose_pos (by omega)
    have hb : 0 < (k+1).multichoose z.2 := by
      rw [Nat.multichoose_eq]
      exact Nat.choose_pos (by omega)
    positivity
  · exact ⟨(0,k), mem_antidiagonal.mpr (by simp)⟩

private theorem count_bound (k : ℕ) : (3*k+1).choose k ≤ 2 * 7^k := by
  have hb : 2^(3*k+1-k) * (3*k+1).choose k ≤ 3^(3*k+1) := by
    have h := Finset.single_le_sum
      (f := fun a => 1^a * 2^(3*k+1-a) * (3*k+1).choose a)
      (s := range (3*k+1+1)) (a := k) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    have ha := add_pow (1 : ℕ) 2 (3*k+1)
    simp only [Nat.cast_id] at ha
    rw [← ha] at h
    simpa using h
  have hp : 3^(3*k+1) ≤ (2 * 7^k) * 2^(3*k+1-k) := by
    rw [show 3*k+1-k = 2*k+1 by omega, pow_succ, pow_mul, pow_succ 2, pow_mul]
    calc
      _ ≤ (7 * 2^2)^k * 4 := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by decide)
      _ = _ := by rw [mul_pow]; ring
  rw [Nat.mul_comm] at hb
  exact Nat.le_of_mul_le_mul_right (hb.trans hp) (by positivity)

theorem form_bound (k : ℕ) {X Y A : ℤ} (hx : 0 < X) (hy : 0 < Y)
    (hxa : X ≤ A) (hya : Y ≤ A) : form k X Y ≤ 2 * (7*A)^k := by
  have ha : 0 < A := hx.trans_le hxa
  have h : form k X Y ≤ R (k+1) (k+1) (k+1) 1 1 * A^k := by
    unfold form
    rw [R, R, Finset.sum_mul]
    apply sum_le_sum
    intro z hz
    have he : z.1 + z.2 = k := mem_antidiagonal.mp hz
    simp only [one_pow, mul_one, mul_assoc]
    have hb : Y^z.1 * X^z.2 ≤ A^k := by
      rw [← he, pow_add]
      gcongr
    gcongr
  rw [total, Nat.multichoose_eq, show k+1+(k+1)+k-1 = 3*k+1 by omega] at h
  apply h.trans
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_bound k) (by positivity)

end Erdos699.Pade
