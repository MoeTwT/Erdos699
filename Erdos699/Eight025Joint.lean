module

public import Erdos699.Eight025JointBase
public import Erdos699.Eight025Scale

/-!
# Comparing both indices with the weighted shared prime powers
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Residual
open Slots Nine Finset FlatThree.P87

set_option Elab.async false
set_option maxHeartbeats 3500000

set_option exponentiation.threshold 1000000000 in
theorem joint_of_weight {n j U L : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hn : 2^500000000 ≤ n) (hs : ((residues n 3).map m).sum = 259)
    (hu : ((residues n 3).map m).dot (levels n) < U)
    (hl : L + U + 259 + 12 ≤ 357000000) :
    n^L * sharedWeight n j ^ 1000000 < (j*(n-j))^87000000 := by
  have h0 : 1 < n := by clear * - hij hj; omega
  have hb := bound_peaks h0
  rw [slot_pack hij hj hbad, hs] at hb
  have hw : 0 < sharedWeight n j := prod_pos fun _ hp =>
    pow_pos (pow_pos (mem_filter.mp hp).2.pos _) _
  exact joint_scale h0 hw (joint_raw hij hj hbad) hn (by decide) (by decide) hb
    (by clear * - hl hu; omega)

end Erdos699.Peaks.Eight.Residual
