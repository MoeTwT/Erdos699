module

public import Erdos699.EightFirst
public import Erdos699.EightEarlySixCaps
public import Erdos699.EightEarlyPoly36Case122

/-!
# Exclude the assignments with 3 and 7 at positions 0 and 1 and 2 and 5 at 3 and 6

The two weights at 0 and 1 are equal. The upper estimates therefore
only need to distinguish the two assignments of 2 and 5.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 3000000

theorem no_0136 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h01 : (pos 3 = 0 ∧ pos 7 = 1) ∨ (pos 3 = 1 ∧ pos 7 = 0))
    (h36 : (pos 2 = 3 ∧ pos 5 = 6) ∨ (pos 5 = 3 ∧ pos 2 = 6)) : False := by
  obtain ⟨F,hF,hb,hv⟩ := P36Case122.witness hij hj
  have h := numerical (M:=420) (E:=150) (C:=5769) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  obtain ⟨hs,hs'⟩ := Grid.LastSix.both (large hij hj hbad) (by omega)
  have h37 : P36Case122.m (pos 3) = 60 ∧ P36Case122.m (pos 7) = 60 := by
    rcases h01 with ⟨h3,h7⟩ | ⟨h3,h7⟩ <;> rw [h3,h7] <;> decide
  have h25 : (P36Case122.m (pos 2) = 51 ∧ P36Case122.m (pos 5) = 30) ∨
      (P36Case122.m (pos 2) = 30 ∧ P36Case122.m (pos 5) = 51) := by
    rcases h36 with ⟨h2,h5⟩ | ⟨h5,h2⟩ <;> rw [h2,h5] <;> decide
  simp only [levels, Quad.pack] at hs hs'
  rcases h25 with ⟨h2,h5⟩ | ⟨h2,h5⟩ <;>
    simp only [Quad.map, Quad.pack, Quad.dot, Quad.sum, h37.1, h37.2, h2, h5] at h <;>
    omega

end Erdos699.Peaks.Eight
