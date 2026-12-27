module

public import Erdos699.EightEarlyRoad2001Poly
public import Erdos699.EightEarlyRoad2001Rows
public import Erdos699.EightFirst

/-!
# Excluding 2001 using two prime powers at one position
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Road2001
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def excluded : List Quad := [⟨2,0,0,1⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ r, pos r < 8) (hd : ∀ r, top n 8 r ∣ n-pos r)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := Poly.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=689) (E:=224) (C:=10563) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  have h := bound hij hj hbad ht hd hw
  rw [hw] at hl
  change 224000000 ≤ Quad.dot ⟨99,57,57,125⟩ (levels n) + 338 + 105 at hl
  clear * - h hl
  omega

end Erdos699.Peaks.Eight.Road2001
