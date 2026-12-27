module

public import Erdos699.EightSeven2071Upper
public import Erdos699.EightSeven2071Poly125
public import Erdos699.EightFirst

/-!
# Excluding the order 2071

The interpolation lower bound and the joint upper bound use the same
four weights in the order of the primes 2, 3, 5, 7.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Seven2071
open Slots Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def excluded : List Quad := [⟨2,0,7,1⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨F,hF,hb,hv⟩ := P125.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=845) (E:=344) (C:=9849) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hw
  rw [hw] at hl
  change 344000000 ≤ Quad.dot ⟨125,155,48,138⟩ (levels n) + 466 + 98 at hl
  have hu := bound (ReverseSeven.of_pack hij hj hbad ht hd hw)
  clear * - hu hl
  omega

end Erdos699.Peaks.Eight.Seven2071
