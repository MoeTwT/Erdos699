module

public import Erdos699.EightSix2061Poly74
public import Erdos699.EightFirst
public import Erdos699.EightResidualBounds
import all Erdos699.EightResidualBounds

/-!
# Degree-74 interpolation lower bound for every row of order 2061

The certificate includes both polynomials and a positive combination
of their leading forms. No restriction on the depth at seven is needed.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061
open Slots Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem lower74 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩) :
    200999669 ≤ Quad.dot ⟨71,91,34,83⟩ (levels n) := by
  obtain ⟨pos,ht,hd,hw⟩ := Residual.positions hij hj hbad hr
  obtain ⟨F,hF,hb,hv⟩ := P74.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=491) (E:=201) (C:=5282) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at hl
  change 201000000 ≤ Quad.dot ⟨71,91,34,83⟩ (levels n) + 279 + 52 at hl
  clear * - hl
  omega

end Erdos699.Peaks.Eight.Six2061
