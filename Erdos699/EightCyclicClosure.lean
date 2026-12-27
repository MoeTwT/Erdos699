module

public import Erdos699.EightCyclicReduction
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.SpectralBound.Inequality

/-!
# Excluding the repeated placement

The cyclic height theorem is instantiated with its two proofs from the
formalization of Beal's conjecture. No height hypothesis remains.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Erdos699.Peaks.Eight

theorem repeated_placement {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hr : hasCollision (residues n 3)) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  exact exclude_of_global
    (global_of_spectral @Spectral.inequality localBridge) hij hj hr

end Erdos699.CyclicEight
