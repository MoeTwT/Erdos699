module

public import Erdos699.EightFirst
public import Erdos699.EightOrd0341Poly194
public import Erdos699.EightPoly1034
public import Erdos699.EightPoly139

/-!
# Interpolation bounds for the order 0341
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341
open Slots Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,3,4,1⟩)
    (hu : Quad.dot ⟨109,67,53,111⟩ (levels n) < 246998000 ∨
      Quad.dot ⟨75,34,26,52⟩ (levels n) < 136998000 ∨
      Quad.dot ⟨90,46,37,77⟩ (levels n) < 182998000) : False := by
  rcases hu with h | h | h
  · obtain ⟨F,hF,hb,hv⟩ := P194.witness hij hj (large hij hj hbad)
    have hl := numerical (M:=641) (E:=247) (C:=16253) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at hl
    change 247000000 ≤ Quad.dot ⟨109,67,53,111⟩ (levels n) + 340 + 162 at hl
    clear * - h hl
    omega
  · obtain ⟨F,hF,hb,hv⟩ := P1034Case102.witness hij hj
    have hl := numerical (M:=343) (E:=137) (C:=5194) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at hl
    change 137000000 ≤ Quad.dot ⟨75,34,26,52⟩ (levels n) + 187 + 51 at hl
    clear * - h hl
    omega
  · obtain ⟨F,hF,hb,hv⟩ := P139.witness hij hj
    have hl := numerical (M:=462) (E:=183) (C:=6522) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at hl
    change 183000000 ≤ Quad.dot ⟨90,46,37,77⟩ (levels n) + 250 + 65 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Ord0341
