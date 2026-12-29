module

public import Erdos699.Eight025Cubic
public import Erdos699.EightConicRows

/-! # Three large labels that account for the entire large-prime part of a row -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025

def Supported (n j t : ℕ) (A : Tri) : Prop :=
  A.good t ∧ 2^150 < Nat.gcd (n-t) (j-A.a) ∧ 2^150 < Nat.gcd (n-t) (j-A.b) ∧
  2^150 < Nat.gcd (n-t) (j-A.c) ∧
  ∀ Z : ℕ, Nat.gcd (n-t) (j-A.a) ∣ Z → Nat.gcd (n-t) (j-A.b) ∣ Z →
    Nat.gcd (n-t) (j-A.c) ∣ Z → n-t ∣ 420*Z

end Erdos699.Peaks.Eight.Cubic025
