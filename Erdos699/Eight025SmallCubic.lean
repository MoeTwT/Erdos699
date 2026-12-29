module

public import Erdos699.Eight025Cubic

/-!
# Integral cubics on the triangular grid

The coefficient of each power of Y is a polynomial in X of complementary
degree. In particular, k is the only coefficient of Y³.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025

set_option Elab.async false

structure SmallPoly where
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

def SmallPoly.val (P : SmallPoly) (X Y : ℤ) : ℤ :=
  P.k*Y^3 + (P.p*X+P.q)*Y^2 + (P.r*X^2+P.s*X+P.u)*Y +
    (P.v*X^3+P.w*X^2+P.x*X+P.y)

end Erdos699.Peaks.Eight.Cubic025
