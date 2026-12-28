module

public import Erdos699.EightFirst
public import Erdos699.EightPoly1034
public import Erdos699.EightPoly1304
public import Erdos699.EightOrd0341Poly194
public import Erdos699.EightOrd0143Poly232

/-!
# Four interpolation inequalities at the positions 0, 4, 1 and 3

The losses include the sum of the four multiplicities and the integral
part of the coefficient bound divided by 100.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0413
open Slots Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,4,1,3⟩)
    (hu : Quad.dot ⟨75,26,52,34⟩ (levels n) < 136999762 ∨
      Quad.dot ⟨72,28,54,36⟩ (levels n) < 138999760 ∨
      Quad.dot ⟨109,53,111,67⟩ (levels n) < 246999498 ∨
      Quad.dot ⟨145,61,131,78⟩ (levels n) < 303999284) : False := by
  rcases hu with h | h | h | h
  · obtain ⟨F,hF,hb,hv⟩ := P1034Case102.witness hij hj
    have hl := numerical (M:=343) (E:=137) (C:=5194) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at hl
    change 137000000 ≤ Quad.dot ⟨75,26,52,34⟩ (levels n) + 187 + 51 at hl
    clear * - h hl
    omega
  · obtain ⟨F,hF,hb,hv⟩ := P1304Case106.witness hij hj (large hij hj hbad)
    have hl := numerical (M:=351) (E:=139) (C:=5013) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at hl
    change 139000000 ≤ Quad.dot ⟨72,28,54,36⟩ (levels n) + 190 + 50 at hl
    clear * - h hl
    omega
  · obtain ⟨F,hF,hb,hv⟩ := Ord0341.P194.witness hij hj (large hij hj hbad)
    have hl := numerical (M:=641) (E:=247) (C:=16253) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at hl
    change 247000000 ≤ Quad.dot ⟨109,53,111,67⟩ (levels n) + 340 + 162 at hl
    clear * - h hl
    omega
  · obtain ⟨F,hF,hb,hv⟩ := Ord0143.P232.witness hij hj (large hij hj hbad)
    have hl := numerical (M:=772) (E:=304) (C:=30116) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at hl
    change 304000000 ≤ Quad.dot ⟨145,61,131,78⟩ (levels n) + 415 + 301 at hl
    clear * - h hl
    omega

end Erdos699.Peaks.Eight.Ord0413
