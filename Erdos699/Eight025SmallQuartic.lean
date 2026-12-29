module

public import Erdos699.Eight025SmallCubic
public import Mathlib.Data.Finset.Card

/-!
# Integral polynomials of total degree at most four

Coefficients are grouped by decreasing powers of Y and then X.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025

set_option Elab.async false

structure Poly where
  k : ℤ
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ
  u : ℤ
  v : ℤ
  w : ℤ
  x : ℤ
  y : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

def Poly.val (P : Poly) (X Y : ℤ) : ℤ :=
  P.k*Y^4 + (P.p*X+P.q)*Y^3 + (P.r*X^2+P.s*X+P.u)*Y^2 +
    (P.v*X^3+P.w*X^2+P.x*X+P.y)*Y + (P.a*X^4+P.b*X^3+P.c*X^2+P.d*X+P.e)

end Erdos699.Peaks.Eight.Quartic025
