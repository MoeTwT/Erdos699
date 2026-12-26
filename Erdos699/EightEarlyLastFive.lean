module

public import Erdos699.EightFirst
public import Erdos699.EightEarlyLastFiveBound

/-!
# Two assignments with the largest power of 5 at position seven
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LastFive
open Slots Nine

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 3000000

private theorem small : ∀ v ∈ excluded,
    (v.map LastSeven.P75.m).sum ≤ 542 ∧ (v.map P85.m).sum ≤ 491 := by decide +kernel

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨h₁,h₂⟩ := small _ h
  rcases upper (large hij hj hbad) (by omega) h with hu|hu
  · obtain ⟨F,hF,hb,hv⟩ := LastSeven.P75.witness hij hj
    have hl := numerical (M:=542) (E:=223) (C:=5669) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    omega
  · obtain ⟨F,hF,hb,hv⟩ := P85.witness hij hj (large hij hj hbad)
    have hl := numerical (M:=491) (E:=202) (C:=5750) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    omega

end Erdos699.Peaks.Eight.LastFive
