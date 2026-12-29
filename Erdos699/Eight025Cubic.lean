module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.Basic

/-!
# A cubic with prescribed roots on four rows

The two triple rows specify two monic polynomials in the label. An
affine correction times (X−t)(X−u) interpolates the remaining three
points, with a common multiplier K to clear denominators.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025

structure Tri where
  a : ℕ
  b : ℕ
  c : ℕ

def Tri.good (A : Tri) (t : ℕ) : Prop :=
  A.a < A.b ∧ A.b < A.c ∧ A.c ≤ t

def ordering (t u v w : ℕ) : Prop :=
  (t = 3 ∧ u = 4 ∧ v = 6 ∧ w = 7) ∨
  (t = 3 ∧ u = 4 ∧ v = 7 ∧ w = 6) ∨
  (t = 3 ∧ u = 6 ∧ v = 7 ∧ w = 4) ∨
  (t = 4 ∧ u = 6 ∧ v = 7 ∧ w = 3) ∨
  (t = 3 ∧ u = 6 ∧ v = 4 ∧ w = 7) ∨
  (t = 3 ∧ u = 7 ∧ v = 4 ∧ w = 6) ∨
  (t = 3 ∧ u = 7 ∧ v = 6 ∧ w = 4) ∨
  (t = 4 ∧ u = 6 ∧ v = 3 ∧ w = 7) ∨
  (t = 4 ∧ u = 7 ∧ v = 3 ∧ w = 6) ∨
  (t = 4 ∧ u = 7 ∧ v = 6 ∧ w = 3) ∨
  (t = 6 ∧ u = 7 ∧ v = 3 ∧ w = 4) ∨
  (t = 6 ∧ u = 7 ∧ v = 4 ∧ w = 3)

def Tri.P (A : Tri) (Y : ℤ) : ℤ := (Y-A.a)*(Y-A.b)*(Y-A.c)

def H (t u : ℤ) (A B : Tri) (X Y : ℤ) : ℤ :=
  (u-X)*A.P Y + (X-t)*B.P Y

def D (t u X : ℤ) : ℤ := (X-t)*(X-u)

structure Coeff where
  K : ℤ
  L : ℤ
  M : ℤ
  R : ℤ

def coeff (t u v w : ℤ) (A B : Tri) (e f g : ℤ) : Coeff :=
  let h := H t u A B
  let p := D t u v
  let q := D t u w
  let l := -(h w e)*p*(f-e)*(v-w)
  let m := -(h v g)*q*(f-e) + h w e*p*(f-e) + (h w f-h w e)*p*(g-e)
  let r := -(h w f-h w e)*p*(v-w)
  ⟨q*p*(f-e)*(v-w), l-m*w-r*e, m, r⟩

def eval (t u : ℤ) (A B : Tri) (c : Coeff) (X Y : ℤ) : ℤ :=
  c.K*H t u A B X Y + D t u X * (c.L + c.M*X + c.R*Y)

def F (t u v w : ℕ) (A B : Tri) (e f g : ℕ) (X Y : ℤ) : ℤ :=
  eval t u A B (coeff t u v w A B e f g) X Y

end Erdos699.Peaks.Eight.Cubic025
