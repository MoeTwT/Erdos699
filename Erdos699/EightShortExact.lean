module

public import Erdos699.EightAbsBase

/-!
# Small polynomials for two rows in the same placement

The four positions are 0, 1, 2 and 6. The order at zero may differ
from the common order at the other three positions.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan
open Abs Polynomial

def GoodPoly (P : ℤ[X]) (d : ℕ) : Prop :=
  P.natDegree ≤ d ∧ 0 < P.coeff d ∧ ∀ i, (P.coeff i).natAbs ≤ 2^100

def ExactData (k₀ k a b d : ℕ) : Prop :=
  ∃ A B D : ℤ[X], GoodPoly A a ∧ GoodPoly B b ∧ GoodPoly D d ∧
    ∀ s : ℕ, (s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 6) →
      ∀ i < (if s = 0 then k₀ else k), jet (form A B D s) s i = 0

end Erdos699.Peaks.Eight.ShortSpan
