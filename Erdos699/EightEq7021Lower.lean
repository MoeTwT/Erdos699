module

public import Erdos699.EightFirst
public import Erdos699.EightEqTree7021
public import Erdos699.EightEq7021Poly127
public import Erdos699.EightSeven2071Poly125

/-!
# Two interpolation bounds for the order 7021

The new pair of degree 127 supplies the first inequality. Degree 125,
previously used for the order 2071, deals with the other leaves.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord7021
open Slots Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨7,0,2,1⟩) (hu : ProductTree.Valid table (levels n)) : False := by
  rcases upper hu (levels_max (by omega)) with h | h
  · obtain ⟨F,hF,hb,hv⟩ := P127.witness hij hj (large hij hj hbad)
    have hl := numerical (M:=823) (E:=332) (C:=10244) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at hl
    change 332000000 ≤ Quad.dot ⟨46,151,128,127⟩ (levels n) + 452 + 102 at hl
    clear * - h hl
    omega
  · obtain ⟨F,hF,hb,hv⟩ := Seven2071.P125.witness hij hj (large hij hj hbad)
    have hl := numerical (M:=845) (E:=344) (C:=9849) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at hl
    change 344000000 ≤ Quad.dot ⟨48,155,125,138⟩ (levels n) + 466 + 98 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Ord7021
