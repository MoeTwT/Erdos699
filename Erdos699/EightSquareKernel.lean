module

public import Erdos699.EightSquareWeights
public import Erdos699.EightSquareBound
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.SpectralBound.Inequality

/-!
# A lower bound for the squarefree part of three consecutive terms

For the two orders 2061 and 2071 every division of n(n-1)(n-2) by a
square leaves a quotient larger than the seventeenth hundredth power
of the row. In particular this holds after removing the largest square.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem square_quotient {n j T R : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩ ∨ residues n 3 = ⟨2,0,7,1⟩)
    (he : n*(n-1)*(n-2) = T^2 * R) : n^17 < R^100 := by
  obtain ⟨ha,hb,hd⟩ := SquareWeights.peaks hij hj hbad hr
  exact CyclicEight.Squares.bound
    (global_of_spectral @Spectral.inequality localBridge)
    (large hij hj hbad) (by omega) ha hb hd (SquareWeights.strong hij hj hbad hr) he

theorem squarefree_part {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩ ∨ residues n 3 = ⟨2,0,7,1⟩) :
    ∃ T R : ℕ, n*(n-1)*(n-2) = T^2 * R ∧ Squarefree R ∧ n^17 < R^100 := by
  obtain ⟨T,R,he,hs⟩ := exists_sq_mul_squarefree (n*(n-1)*(n-2))
  exact ⟨T,R,he.symm,hs,square_quotient hij hj hbad hr he.symm⟩

theorem of_small_square_quotient {n j T R : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hr : residues n 3 = ⟨2,0,6,1⟩ ∨ residues n 3 = ⟨2,0,7,1⟩)
    (he : n*(n-1)*(n-2) = T^2 * R) (hR : R^100 ≤ n^17) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hbad
  exact (square_quotient hij hj hbad hr he).not_ge hR

end Erdos699.Peaks.Eight
