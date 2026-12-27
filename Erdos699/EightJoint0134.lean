module

public import Erdos699.EightFirst
public import Erdos699.EightJoint0134Rows
public import Erdos699.EightPoly1430

/-!
# Excluding position pattern 0134
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Joint0134
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def excluded : List Quad := [⟨0,1,3,4⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := Erdos699.Peaks.Eight.P1430Case142.witness hij hj
  have hl := numerical (M:=476) (E:=186) (C:=7101) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  rw [hw] at hl
  change 186000000 ≤ Quad.dot ⟨89,76,52,38⟩ (levels n) + 255 + 71 at hl
  have h := bound hij hj hbad
    (by simpa only [show pos 2 = 0 from congrArg Quad.a hw] using hd 2)
    (by simpa only [show pos 3 = 1 from congrArg Quad.b hw] using hd 3)
    (by simpa only [show pos 5 = 3 from congrArg Quad.c hw] using hd 5)
    (by simpa only [show pos 7 = 4 from congrArg Quad.d hw] using hd 7)
  clear * - h hl
  omega

end Erdos699.Peaks.Eight.Joint0134
