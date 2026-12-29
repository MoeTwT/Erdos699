module

public import Erdos699.EightNeighbor57
public import Erdos699.EightNeighborReal57Third
public import Erdos699.EightP27bRank
import Mathlib.Tactic.Linarith

/-!
# A third joint 5,7 estimate

The good-prime bound uses the weights from the second 2,7 certificate.
This yields a stronger restriction for smaller powers of 5.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors
open Nine FourPoint
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

theorem third57 {n : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    4840180000000 ≤ price57 5892 6358 564 28000 (levels n).d (levels n).c := by
  have hrank : PairRank 2250 3642 4108 0 564 12377 97620 :=
    permute_rank P27bFloor.uniform_rank (by decide)
  exact price_lower57 (x:=2250) (y:=3642) (z:=4108) (k:=564) (H:=28000)
    (r:=12377) (A:=-386398) (B:=97620) (C:=484018) hrank Real57Third.arch
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) hn hin

theorem third_corner57 {n d c : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w)
    (h : price57 5892 6358 564 28000 d c < 4840180000000) :
    (levels n).d < d ∨ (levels n).c < c := by
  by_contra! h'
  exact (not_lt_of_ge ((third57 hn hin).trans (price57_anti (by decide) h'.1 h'.2))) h

theorem middle_five {n : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    (levels n).d < 722889 ∨ (levels n).c < 730000 :=
  third_corner57 hn hin (by decide +kernel)

theorem lower_five {n : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    (levels n).d < 726873 ∨ (levels n).c < 706000 :=
  third_corner57 hn hin (by decide +kernel)

end Erdos699.Peaks.Eight.Hk.Neighbors
