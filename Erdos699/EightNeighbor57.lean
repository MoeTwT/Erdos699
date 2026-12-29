module

public import Erdos699.EightNeighborPermute
public import Erdos699.EightNeighborReal57Reuse
public import Erdos699.EightP27cRank
import Mathlib.Tactic.Linarith

/-!
# The joint 5,7 bound from the 2,7 factorial certificate

The 2,7 certificate counts good-prime ranks for multiplicities
2277, 4565, 3158, 0. The same count with the middle entries exchanged
controls the poles 0, 49, 50. The small-prime and real bounds are
independent of this relabelling.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors
open Nine FourPoint
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

theorem bound57 {n : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    4815540000000 ≤ price57 5435 6842 177 29200 (levels n).d (levels n).c := by
  have hrank : PairRank 2277 3158 4565 0 177 11868 91650 :=
    permute_rank P27cFloor.uniform_rank (by decide)
  exact price_lower57 (x:=2277) (y:=3158) (z:=4565) (k:=177) (H:=29200)
    (r:=11868) (A:=-389904) (B:=91650) (C:=481554) hrank Real57Reuse.arch
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) hn hin

theorem price57_anti {I J k H u v u' v' : ℕ} (hk : 0 < k)
    (hu : u ≤ u') (hv : v ≤ v') :
    price57 I J k H u' v' ≤ price57 I J k H u v := by
  unfold price57
  have h₁ := Nat.mul_le_mul_left (H*1000) hu
  have h₂ := Nat.mul_le_mul_left (H*1000) hv
  exact Nat.add_le_add (Nat.add_le_add le_rfl
    (Six2061.peak_mono (by omega) (Nat.sub_le_sub_left h₂ _)))
    (Six2061.peak_mono (by omega) (Nat.sub_le_sub_left h₁ _))

theorem corner57 {n d c : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w)
    (h : price57 5435 6842 177 29200 d c < 4815540000000) :
    (levels n).d < d ∨ (levels n).c < c := by
  by_contra! h'
  exact (not_lt_of_ge ((bound57 hn hin).trans (price57_anti (by decide) h'.1 h'.2))) h

theorem high_seven {n : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    (levels n).d < 700000 ∨ (levels n).c < 748637 :=
  corner57 hn hin (by decide +kernel)

theorem higher_seven {n : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    (levels n).d < 721500 ∨ (levels n).c < 731511 :=
  corner57 hn hin (by decide +kernel)

end Erdos699.Peaks.Eight.Hk.Neighbors
