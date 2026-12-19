module

public import Erdos699.Pade

/-!
# Asymmetric integer Padé forms

We use the three independent degrees in the Pascal identity underlying
the symmetric form. Keeping them independent permits a different bound
for each of the two prime powers. The second form has a sharper bound
obtained by summing a truncated negative binomial series.
-/

@[expose] public section
namespace Erdos699.Pade.Asym
open Finset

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

theorem identity (x y z : ℕ) {A B D : ℤ} (h : A = B+D) :
    A^(x+z+1) * R (y+1) (x+1) (z+1) B (-D) -
    B^(x+y+1) * R (z+1) (x+1) (y+1) A D =
      (-1)^y * D^(y+z+1) * R (x+1) (y+1) (z+1) B A := by
  have hz := all_zero x y z h
  unfold Z at hz
  rw [show y+(z+1) = y+z+1 by omega, show x+1+(z+1)-1 = x+z+1 by omega,
    show x+1+y = x+y+1 by omega, pow_succ (-1 : ℤ)] at hz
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

theorem R_pos (a b c : ℕ) {X Y : ℤ} (hx : 0 < X) (hy : 0 < Y) :
    0 < R (a+1) (b+1) (c+1) X Y := by
  rw [R]
  apply sum_pos
  · intro z _
    have ha : 0 < (b+1).multichoose z.1 := by
      rw [Nat.multichoose_eq]
      exact Nat.choose_pos (by omega)
    have hb : 0 < (c+1).multichoose z.2 := by
      rw [Nat.multichoose_eq]
      exact Nat.choose_pos (by omega)
    positivity
  · exact ⟨(0,a), mem_antidiagonal.mpr (by simp)⟩

theorem first_bound (x y z : ℕ) {A B : ℤ} (hb : 0 < B) (hba : B ≤ A) :
    R (x+1) (y+1) (z+1) B A ≤ ((x+y+z+1).choose x : ℤ) * A^x := by
  have ha := hb.trans_le hba
  have hh : R (x+1) (y+1) (z+1) B A ≤ R (x+1) (y+1) (z+1) 1 1 * A^x := by
    rw [R, R, Finset.sum_mul]
    apply sum_le_sum
    intro t ht
    have he : t.1+t.2 = x := mem_antidiagonal.mp ht
    simp only [one_pow, mul_one, mul_assoc]
    have h : A^t.1 * B^t.2 ≤ A^x := by rw [← he, pow_add]; gcongr
    gcongr
  rw [total, Nat.multichoose_eq, show y+1+(z+1)+x-1 = x+y+z+1 by omega] at hh
  exact hh

private theorem geometric (z x : ℕ) {A B D : ℤ} (ha : A = B+D) (hb : 0 < B) (hd : 0 < D) :
    B^x * R (z+1) x 1 A D ≤ A^(z+x) := by
  have hab : B ≤ A := by omega
  induction z generalizing x with
  | zero =>
    simp only [R, Nat.antidiagonal_zero, Finset.sum_singleton, Nat.multichoose_zero_right,
      Nat.cast_one, pow_zero, mul_one, zero_add]
    gcongr
  | succ z ih =>
    induction x with
    | zero =>
      rw [Rb0]
      simp
    | succ x ix =>
      rw [Rb, pow_succ, mul_add]
      calc
        _ = B * (B^x * R (z+1+1) x 1 A D) +
            D * (B^(x+1) * R (z+1) (x+1) 1 A D) := by ring
        _ ≤ B * A^(z+1+x) + D * A^(z+(x+1)) :=
          add_le_add (mul_le_mul_of_nonneg_left ix hb.le) (mul_le_mul_of_nonneg_left (ih _) hd.le)
        _ = _ := by rw [show z+1+x = z+(x+1) by omega, ← add_mul, ← ha,
          show z+1+(x+1) = z+(x+1)+1 by omega, pow_succ']

theorem second_bound (x y z : ℕ) {A B D : ℤ} (ha : A = B+D) (hb : 0 < B) (hd : 0 < D) :
    B^(x+y+1) * R (z+1) (x+1) (y+1) A D ≤ ((y+z).choose z : ℤ) * A^(x+z+1) * B^y := by
  have ha' : 0 < A := by omega
  have hh : R (z+1) (x+1) (y+1) A D ≤
      ((y+z).choose z : ℤ) * R (z+1) (x+1) 1 A D := by
    rw [R, R, Finset.mul_sum]
    apply sum_le_sum
    intro t ht
    have he : t.1+t.2 = z := mem_antidiagonal.mp ht
    have h : (y+1).multichoose t.2 ≤ (y+z).choose z := by
      rw [Nat.multichoose_eq, show y+1+t.2-1 = t.2+y by omega,
        Nat.choose_symm_of_eq_add (rfl : t.2+y = t.2+y),
        ← Nat.choose_symm_of_eq_add (rfl : y+z = y+z)]
      exact Nat.choose_le_choose _ (by omega)
    simp only [show Nat.multichoose 1 t.2 = 1 by simp, Nat.cast_one, mul_one]
    calc
      _ ≤ ((x+1).multichoose t.1 : ℤ) * (y+z).choose z * D^t.1 * A^t.2 := by gcongr
      _ = _ := by ring
  calc
    _ ≤ B^(x+y+1) * (((y+z).choose z : ℤ) * R (z+1) (x+1) 1 A D) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = ((y+z).choose z : ℤ) * (B^(x+1) * R (z+1) (x+1) 1 A D) * B^y := by
      rw [show x+y+1 = x+1+y by omega, pow_add]; ring
    _ ≤ ((y+z).choose z : ℤ) * A^(z+(x+1)) * B^y := by
      have h := geometric z (x+1) ha hb hd
      gcongr
    _ = _ := by rw [show z+(x+1) = x+z+1 by omega]

end Erdos699.Pade.Asym
