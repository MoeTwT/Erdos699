module

public import Erdos699.TenMode

/-!
# Bounding both Padé forms by their generating functions

At 1/M the generating function for R has a positive series and a simple
value. An induction using Pascal's identity gives the corresponding
coefficient bound with all denominators already cleared.
-/

@[expose] public section
namespace Erdos699.Pade.Ten
open Finset

private theorem Rb0 (a c : ℕ) (X Y : ℤ) :
    R (a+1) 0 c X Y = (c.multichoose a : ℤ) * X^a := by
  cases a with
  | zero => simp [R]
  | succ a => simp [R, Finset.Nat.sum_antidiagonal_succ]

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

private theorem series (a b c : ℕ) {X Y M : ℤ}
    (hx : 0 < X) (hy : 0 < Y) (hxm : X < M) (hym : Y < M) :
    (M-Y)^b * (M-X)^c * R (a+1) b c X Y ≤ M^(a+b+c) := by
  have hm : 0 < M := hx.trans hxm
  have h1 : 0 < M-Y := sub_pos.mpr hym
  have h2 : 0 < M-X := sub_pos.mpr hxm
  induction a generalizing b c with
  | zero =>
    simp only [R, Nat.antidiagonal_zero, Finset.sum_singleton, Nat.multichoose_zero_right,
      Nat.cast_one, pow_zero, mul_one, zero_add, pow_add]
    gcongr <;> omega
  | succ a ih =>
    induction b with
    | zero =>
      induction c with
      | zero => simp [Rb0]; positivity
      | succ c ic =>
        rw [Rc, pow_succ (M-X), mul_add]
        calc
          _ = (M-X) * ((M-Y)^0 * (M-X)^c * R (a+1+1) 0 c X Y) +
              X * ((M-Y)^0 * (M-X)^(c+1) * R (a+1) 0 (c+1) X Y) := by ring
          _ ≤ (M-X) * M^(a+1+0+c) + X * M^(a+0+(c+1)) :=
            add_le_add (mul_le_mul_of_nonneg_left ic h2.le)
              (mul_le_mul_of_nonneg_left (ih _ _) hx.le)
          _ = _ := by
            rw [show a+0+(c+1) = a+1+0+c by omega, ← add_mul, sub_add_cancel,
              show a+1+0+(c+1) = a+1+0+c+1 by omega, pow_succ']
    | succ b ib =>
      rw [Rb, pow_succ (M-Y), mul_add]
      calc
        _ = (M-Y) * ((M-Y)^b * (M-X)^c * R (a+1+1) b c X Y) +
            Y * ((M-Y)^(b+1) * (M-X)^c * R (a+1) (b+1) c X Y) := by ring
        _ ≤ (M-Y) * M^(a+1+b+c) + Y * M^(a+(b+1)+c) :=
          add_le_add (mul_le_mul_of_nonneg_left ib h1.le)
            (mul_le_mul_of_nonneg_left (ih _ _) hy.le)
        _ = _ := by
          rw [show a+(b+1)+c = a+1+b+c by omega, ← add_mul, sub_add_cancel,
            show a+1+(b+1)+c = a+1+b+c+1 by omega, pow_succ']

theorem form_bound {m b c e f r : ℕ} {X Y M W T : ℤ}
    (hx : 0 < X) (hy : 0 < Y) (hxm : X < M) (hym : Y < M) (hw : 0 < W)
    (hs : e+f ≤ 1) (h : W^(b+c)*M^(m+b+c) ≤ ((M-Y)^b*(M-X)^c)*T) :
    W^(b*r+c*r+e+f+1) * R (m*r+1) (b*r+e+1) (c*r+f+1) X Y ≤
      (W^2*M^3)*T^r := by
  have hm : 0 < M := hx.trans hxm
  have h1 : 0 < M-Y := sub_pos.mpr hym
  have h2 : 0 < M-X := sub_pos.mpr hxm
  have hR := Asym.R_pos (m*r) (b*r+e) (c*r+f) hx hy
  have hb := series (m*r) (b*r+e+1) (c*r+f+1) hx hy hxm hym
  have ht : ((M-Y)^b*(M-X)^c)^r ≤ (M-Y)^(b*r+e+1)*(M-X)^(c*r+f+1) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    gcongr <;> omega
  have hw' : W^(b*r+c*r+e+f+1) ≤ W^((b+c)*r+2) := by
    rw [add_mul]
    exact pow_le_pow_right₀ (by omega) (by omega)
  have hm' : M^(m*r+(b*r+e+1)+(c*r+f+1)) ≤ M^((m+b+c)*r+3) := by
    rw [add_mul, add_mul]
    exact pow_le_pow_right₀ (by omega) (by omega)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((M-Y)^b*(M-X)^c)^r)
  calc
    _ = W^(b*r+c*r+e+f+1) * (((M-Y)^b*(M-X)^c)^r *
          R (m*r+1) (b*r+e+1) (c*r+f+1) X Y) := by ring
    _ ≤ W^((b+c)*r+2) * M^((m+b+c)*r+3) :=
      mul_le_mul hw' ((mul_le_mul_of_nonneg_right ht hR.le).trans (hb.trans hm'))
        (by positivity) (by positivity)
    _ = (W^2*M^3) * (W^(b+c)*M^(m+b+c))^r := by
      rw [pow_add W, pow_add M, mul_pow, pow_mul W, pow_mul M]; ring
    _ ≤ (W^2*M^3) * (((M-Y)^b*(M-X)^c)*T)^r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by positivity)
    _ = _ := by rw [mul_pow _ T]; ring

end Erdos699.Pade.Ten
