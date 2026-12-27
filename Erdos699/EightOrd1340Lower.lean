module

public import Erdos699.EightFirst
public import Erdos699.EightOrd1340Poly181
public import Erdos699.EightPoly1034

/-!
# Two interpolation bounds for the order 1340

The degree-181 pair supplies the first inequality.
The degree-102 polynomial supplies the second.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord1340
open Slots Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨1,3,4,0⟩)
    (hu : Quad.dot ⟨102,58,53,107⟩ (levels n) < 232998500 ∨
      Quad.dot ⟨52,34,26,75⟩ (levels n) < 136998500) : False := by
  rcases hu with h | h
  · obtain ⟨F,hF,hb,hv⟩ := P181.witness hij hj (large hij hj hbad)
    have hl := numerical (M:=600) (E:=233) (C:=16582) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at hl
    change 233000000 ≤ Quad.dot ⟨102,58,53,107⟩ (levels n) + 320 + 165 at hl
    clear * - h hl
    omega
  · obtain ⟨F,hF,hb,hv⟩ := P1034Case102.witness hij hj
    have hl := numerical (M:=343) (E:=137) (C:=5194) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at hl
    change 137000000 ≤ Quad.dot ⟨52,34,26,75⟩ (levels n) + 187 + 51 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Ord1340
