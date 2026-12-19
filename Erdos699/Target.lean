/-
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSES/Apache-2.0.txt.

The statement of Erdos699.erdos_699 at google-deepmind/formal-conjectures
052e41081fc7cd924311c33dbde51b56b2d6dd40, FormalConjectures/ErdosProblems/699.lean.
Stored as a proposition so that stating the open question introduces no proof.
-/
module

public import Mathlib

@[expose] public section
namespace Erdos699

def Statement : Prop :=
    ∀ n i j : ℕ,
      1 ≤ i →
      i < j →
      j ≤ n / 2 →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)

end Erdos699
