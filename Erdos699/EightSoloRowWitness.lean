module

public import Erdos699.EightSoloRoots
public import Erdos699.EightSoloStrong

/-! # Ordered roots with their required singularities -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Quartic025

def RowWitness (P : Poly) (n j t : ℕ) (R : Roots) : Prop :=
  R.a ≤ R.b ∧ R.b ≤ R.c ∧ R.c ≤ R.d ∧ R.d ≤ t ∧ R.labels = strongMarks n j t ∧
  (R.a = R.b → Singular P t R.a) ∧ (R.b = R.c → Singular P t R.b) ∧
  (R.c = R.d → Singular P t R.c) ∧ (R.a = R.c → TriplePoint P t R.a) ∧
  (R.b = R.d → TriplePoint P t R.b)

end Erdos699.Peaks.Eight.Solo
