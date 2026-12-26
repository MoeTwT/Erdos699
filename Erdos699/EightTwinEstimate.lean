module

public import Erdos699.FourteenEdgeLink
public import Erdos699.NineJoint

/-!
# Bounds for pairs of primes outside a repeated position
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Twins
open Slots Nine Fourteen Finset

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

theorem estimate {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n)
    (r : Erdos699.Seven.JointPade.Pair) (hr : r.numeric 1000000 100000000)
    (hc : r.seed.common) :
    min (low 9 1000000 n r.left.p) r.left.cap +
      min (low 9 1000000 n r.right.p) r.right.cap < r.seed.C := by
  let joint : Nine.Joint := ⟨r.seed,.one r.left,.one r.right⟩
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 9) n p
  exact joint.soundAt hn (by decide) ((show 9 ≤ 14 by decide).trans hn14) ht hd
    (show joint.numeric 1000000 100000000 from ⟨rfl,hr⟩) hc (Or.inl rfl)

end Erdos699.Peaks.Eight.Twins
