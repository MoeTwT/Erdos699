module

public import Erdos699.EightFirst
public import Erdos699.EightEarlyBothBound

/-!
# Two further exclusions with the largest power of 2 at position seven
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.SevenAtTwo
open Slots Nine

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 3000000

private theorem small : ∀ r ∈ excluded, (r.map P57.m).sum ≤ 349 := by decide +kernel

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := P57.witness hij hj
  have hlow := numerical (M:=349) (E:=142) (C:=3740) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have hu := upper (large hij hj hbad) (by omega) h
  have hs := small _ h
  omega

end Erdos699.Peaks.Eight.SevenAtTwo
