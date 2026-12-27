module

public import Erdos699.EightFirst
public import Erdos699.EightOrd0431Poly178

/-!
# Interpolation bounds for the order 0431
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0431
open Slots Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,4,3,1⟩)
    (hu : Quad.dot ⟨107,48,60,100⟩ (levels n) < 229998000) : False := by
  obtain ⟨F,hF,hb,hv⟩ := P178.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=588) (E:=230) (C:=15065) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at hl
  change 230000000 ≤ Quad.dot ⟨107,48,60,100⟩ (levels n) + 315 + 150 at hl
  clear * - hu hl
  omega

end Erdos699.Peaks.Eight.Ord0431
