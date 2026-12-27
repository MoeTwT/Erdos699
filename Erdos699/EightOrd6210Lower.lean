module

public import Erdos699.EightFirst
public import Erdos699.EightHkTree6210
public import Erdos699.EightOrd6210Poly142
public import Erdos699.EightEarlySides1602Poly136
public import Erdos699.EightEarlySides6012Poly89

/-!
# Three interpolation bounds for the order 6210

The degree-142 pair gives the first inequality. Degrees 136 and 89
exclude the remaining branches of the upper estimate.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord6210
open Slots Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨6,2,1,0⟩) (hu : ProductTree.Valid table (levels n)) : False := by
  rcases upper hu (levels_max (by omega)) with h | h | h
  · obtain ⟨F,hF,hb,hv⟩ := P142.witness hij hj (large hij hj hbad)
    have hl := numerical (M:=722) (E:=290) (C:=10892) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at hl
    change 290000000 ≤ Quad.dot ⟨47,93,131,132⟩ (levels n) + 403 + 108 at hl
    clear * - h hl
    omega
  · obtain ⟨F,hF,hb,hv⟩ := Sides1602.P136.witness hij hj (large hij hj hbad)
    have hl := numerical (M:=783) (E:=325) (C:=13484) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at hl
    change 325000000 ≤ Quad.dot ⟨46,111,125,165⟩ (levels n) + 447 + 134 at hl
    clear * - h hl
    omega
  · obtain ⟨F,hF,hb,hv⟩ := Sides6012.P89.witness hij hj
    have hl := numerical (M:=488) (E:=199) (C:=5801) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at hl
    change 199000000 ≤ Quad.dot ⟨31,63,88,94⟩ (levels n) + 276 + 58 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Ord6210
