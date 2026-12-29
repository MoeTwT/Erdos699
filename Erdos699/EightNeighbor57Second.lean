module

public import Erdos699.EightNeighbor57
public import Erdos699.EightNeighborReal57Second
public import Erdos699.EightP27aRank
import Mathlib.Tactic.Linarith

/-!
# A second joint 5,7 estimate

The good-prime bound uses the weights from the first 2,7 certificate.
This yields a stronger restriction for larger powers of 5.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors
open Nine FourPoint
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

theorem second57 {n : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    4978190000000 ≤ price57 5324 7021 288 28695 (levels n).d (levels n).c := by
  have hrank : PairRank 2345 2979 4676 0 288 12077 81400 :=
    permute_rank P27aFloor.uniform_rank (by decide)
  exact price_lower57 (x:=2345) (y:=2979) (z:=4676) (k:=288) (H:=28695)
    (r:=12077) (A:=-416419) (B:=81400) (C:=497819) hrank Real57Second.arch
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) hn hin

theorem second_corner57 {n d c : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w)
    (h : price57 5324 7021 288 28695 d c < 4978190000000) :
    (levels n).d < d ∨ (levels n).c < c := by
  by_contra! h'
  exact (not_lt_of_ge ((second57 hn hin).trans (price57_anti (by decide) h'.1 h'.2))) h

theorem high_five {n : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    (levels n).d < 695000 ∨ (levels n).c < 759387 :=
  second_corner57 hn hin (by decide +kernel)

theorem higher_five {n : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    (levels n).d < 687500 ∨ (levels n).c < 767271 :=
  second_corner57 hn hin (by decide +kernel)

end Erdos699.Peaks.Eight.Hk.Neighbors
