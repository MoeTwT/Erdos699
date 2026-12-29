module

public import Erdos699.EightNeighbor35
public import Erdos699.EightNeighbor35RankBRank
public import Erdos699.EightNeighborReal35Second
import Mathlib.Tactic.Linarith

/-!
# A second joint restriction at 3 and 5

Use 4374 = 2 · 3⁷ and 4375 = 7 · 5⁴. Their difference is one, so
the only additional denominator costs are those from 2 and 7.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors
open Nine FourPoint
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

theorem second35 {n : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    17834430000000 ≤ price35 5466 7163 160 60177 (levels n).b (levels n).c := by
  exact price_lower35 (x:=2629) (y:=2837) (z:=4534) (k:=160) (H:=60177)
    (r:=5759) (A:=-1679593) (B:=103850) (C:=1783443)
    Neighbor35RankBFloor.uniform_rank Real35Second.arch
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) hn hin

theorem second_corner35 {n b c : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w)
    (h : price35 5466 7163 160 60177 b c < 17834430000000) :
    (levels n).b < b ∨ (levels n).c < c := by
  by_contra! h'
  exact (not_lt_of_ge ((second35 hn hin).trans (price35_anti (by decide) h'.1 h'.2))) h

theorem larger_five {n : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    (levels n).b < 678472 ∨ (levels n).c < 750000 :=
  second_corner35 hn hin (by decide +kernel)

theorem largest_five {n : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    (levels n).b < 672600 ∨ (levels n).c < 760000 :=
  second_corner35 hn hin (by decide +kernel)

end Erdos699.Peaks.Eight.Hk.Neighbors
