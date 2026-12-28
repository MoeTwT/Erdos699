module

public import Erdos699.EightOrd0162Tree
public import Erdos699.EightOrd0162Legacy
public import Erdos699.EightOrd0162Corners
public import Erdos699.EightNext25Finish
public import Erdos699.EightEarlyFlip1026Poly
public import Erdos699.EightFirst

/-!
# The joint upper bound for 0162

The degree-164 interpolation polynomial gives the second bound in the
tree at these positions. This leaves the strict upper bound for the
degree-188 multiplicities.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162
open Slots Nine Hk

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 7500000

set_option exponentiation.threshold 1000000000

theorem valid {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) (h : Prices (levels n)) :
    ProductTree.Valid table (levels n) :=
  valid_given (legacy_valid hin) (pole_prices hin) (Next25.Rounded.remainingPrices hin)
    (Next25.Rounded.prices_of_ranks Next25.Rounded.ranks0413 hin) h

theorem upper_at {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,1,6,2⟩) (hin : JointSlots.Input n ⟨0,1,6,2⟩)
    (h : Prices (levels n)) : Quad.dot ⟨227,202,72,170⟩ (levels n) < 486998000 := by
  rcases upper (valid hin h) (levels_max (le_trans (by decide) hin.hn14)) with hu | hu
  · exact hu
  obtain ⟨F,hF,hb,hv⟩ := Flip1026.Poly.witness hij hj hin.large
  have hl := numerical (M:=916) (E:=380) (C:=18408) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at hl
  change 380000000 ≤ Quad.dot ⟨199,141,55,128⟩ (levels n) + 523 + 184 at hl
  clear * - hu hl
  omega

end Erdos699.Peaks.Eight.Ord0162
