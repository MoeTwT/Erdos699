module

public import Erdos699.EightFirst
public import Erdos699.EightFourthABound
public import Erdos699.EightPoly101

/-!
# Four exclusions on the positions 0, 1, 3 and 4
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourthA
open Slots Nine

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 3000000

private theorem small : ∀ r ∈ excluded, (r.map P101.m).sum ≤ 337 := by decide +kernel

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := P101.witness hij hj
  have hlow := numerical (M:=337) (E:=134) (C:=4725) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have hu := upper (large hij hj hbad) (by omega) h
  have hs := small _ h
  omega

end Erdos699.Peaks.Eight.FourthA
