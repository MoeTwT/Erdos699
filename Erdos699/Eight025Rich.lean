module

public import Erdos699.Eight025CubicRows

/-! # Three large labels without an assumption on the other prime factors -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025

def Rich (n j t : ℕ) (A : Tri) : Prop :=
  A.good t ∧ 2^150 < Nat.gcd (n-t) (j-A.a) ∧ 2^150 < Nat.gcd (n-t) (j-A.b) ∧
    2^150 < Nat.gcd (n-t) (j-A.c)

theorem rich_of_supported {n j t : ℕ} {A : Tri} (h : Supported n j t A) : Rich n j t A :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

end Erdos699.Peaks.Eight.Cubic025
