module

public import Erdos699.EightNeighbor57
public import Erdos699.EightNeighborReal57Fourth
public import Erdos699.EightNeighbor57RankDRank
import Mathlib.Tactic.Linarith

/-!
# A fourth joint 5,7 bound

A factorial estimate for the orders 2326, 3227, 4447 improves the
constraint when the powers of 5 and 7 have similar logarithms.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors
open Nine FourPoint
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

theorem fourth57 {n : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    4780000000000 ≤ price57 5553 6773 180 29327 (levels n).d (levels n).c := by
  exact price_lower57 (x:=2326) (y:=3227) (z:=4447) (k:=180) (H:=29327)
    (r:=11817) (A:=-389640) (B:=88360) (C:=478000)
    Neighbor57RankDFloor.uniform_rank Real57Fourth.arch
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) hn hin

theorem fourth_corner57 {n d c : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w)
    (h : price57 5553 6773 180 29327 d c < 4780000000000) :
    (levels n).d < d ∨ (levels n).c < c := by
  by_contra! h'
  exact (not_lt_of_ge ((fourth57 hn hin).trans (price57_anti (by decide) h'.1 h'.2))) h

theorem middle_seven {n : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    (levels n).d < 716957 ∨ (levels n).c < 728000 :=
  fourth_corner57 hn hin (by decide +kernel)

theorem lower_seven {n : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    (levels n).d < 712427 ∨ (levels n).c < 735000 :=
  fourth_corner57 hn hin (by decide +kernel)

end Erdos699.Peaks.Eight.Hk.Neighbors
