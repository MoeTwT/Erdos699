module

public import Erdos699.EightFirst
public import Erdos699.EightOrd0162Poly188

/-!
# Interpolation bounds for the order 0162
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162
open Slots Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem main_bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,1,6,2⟩)
    : 486999103 ≤ Quad.dot ⟨227,202,72,170⟩ (levels n) := by
  obtain ⟨F,hF,hb,hv⟩ := P188.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=1179) (E:=487) (C:=22684) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at hl
  change 487000000 ≤ Quad.dot ⟨227,202,72,170⟩ (levels n) + 671 + 226 at hl
  clear * - hl
  omega

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,1,6,2⟩)
    (hu : Quad.dot ⟨227,202,72,170⟩ (levels n) < 486998000) : False := by
  have hl := main_bound hij hj hbad ht hd hw
  clear * - hu hl
  omega

end Erdos699.Peaks.Eight.Ord0162
