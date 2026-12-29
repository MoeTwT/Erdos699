module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation

/-! # Integral bivariate polynomials for the two quintics -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial

abbrev Biv := MvPolynomial (Fin 2) ℤ

def Small (P : Biv) : Prop :=
  P.totalDegree ≤ 5 ∧ ∀ d, (P.coeff d).natAbs ≤ 2^420

end Erdos699.Peaks.Eight.Quint
