module

public import Erdos699.EightFirst
public import Erdos699.EightOrd0143Poly232

/-!
# Interpolation bounds for the order 0143
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143
open Slots Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,1,4,3⟩)
    (hu : Quad.dot ⟨145,131,61,78⟩ (levels n) < 303998000) : False := by
  obtain ⟨F,hF,hb,hv⟩ := P232.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=772) (E:=304) (C:=30116) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at hl
  change 304000000 ≤ Quad.dot ⟨145,131,61,78⟩ (levels n) + 415 + 301 at hl
  clear * - hu hl
  omega

end Erdos699.Peaks.Eight.Ord0143
