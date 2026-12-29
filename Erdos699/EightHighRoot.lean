module

public import Erdos699.EightGeoSignedShapes
public import Erdos699.EightTwentyFourHeavy

/-!
# A small equation at any candidate with twenty-four strong marks

The mass bounds and the four free row counts give two possible exceptional
configurations. The occupied-row estimates rule out both configurations
under the assumption that no such equation exists.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFour
open MvPolynomial Solo ShortSpan

set_option Elab.async false
set_option maxHeartbeats 1600000

theorem root_twenty {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hc : strongCount n j = 24) : Root20 n j := by
  by_contra hne
  rcases remaining24 hij hj hbad hr hc hne with ⟨ho,hf,h3,ht⟩|⟨ho,h3,ht⟩
  · exact heavy_eighteen hij hj hbad hr ho hf h3 ht hne
  · exact heavy_nineteen hij hj hbad hr ho h3 ht hne

end Erdos699.Peaks.Eight.Quint.TwentyFour
