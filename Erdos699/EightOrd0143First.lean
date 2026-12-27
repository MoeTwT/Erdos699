module

public import Erdos699.EightHkCorners0143
public import Erdos699.EightEqLegacy7021A
public import Erdos699.EightEqLegacy7021B
public import Erdos699.EightEqRank
public import Erdos699.EightEqTriple7021
public import Erdos699.EightHk25Inputs
public import Erdos699.EightFreshRows35
public import Erdos699.EightFreshRows57
public import Erdos699.EightHkCut
public import Erdos699.EightOrd0143Legacy
public import Erdos699.EightOrd0341Legacy
public import Erdos699.EightOrd0431Legacy
public import Erdos699.EightOrd1340Legacy
public import Erdos699.EightOrd1340Triple
public import Erdos699.EightOrd6210Legacy0
public import Erdos699.EightOrd6210Legacy1
public import Erdos699.EightOrd6210Legacy2
public import Erdos699.EightOrd6210Legacy3
public import Erdos699.EightOrd6210Triple

/-!
# Initial estimates for the order 0143

Combining these 86 truncated inequalities with the determinant bounds
certifies every row used in the decision tree.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143
open Nine Nine.Combine Hk

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 1000000000

theorem first_bounds {n : ℕ} {w : Quad} (hin : JointSlots.Input n w)
    (h25 : Ord0431.Pairs.Bounds n) :
    ProductTree.Valid (table.take 86) (levels n) := by
  unfold ProductTree.Valid table
  simp only [List.take_succ_cons, List.take_zero, List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Ord1340.Legacy.bound50 hin.large hin.hn14,
    Ord7021.Legacy.bound0 hin.large hin.hn14,
    Ord6210.Legacy.bound0 hin.large hin.hn14,
    Ord1340.Legacy.bound53 hin.large hin.hn14,
    Ord0431.Legacy.bound0 hin.large hin.hn14,
    Ord6210.Legacy.bound1 hin.large hin.hn14,
    Ord6210.Legacy.bound2 hin.large hin.hn14,
    Ord1340.Legacy.bound55 hin.large hin.hn14,
    Ord1340.Legacy.bound56 hin.large hin.hn14,
    Ord6210.Legacy.bound3 hin.large hin.hn14,
    Ord7021.Legacy.bound6 hin.large hin.hn14,
    Ord0143.Legacy.bound0 hin.large hin.hn14,
    Ord6210.Legacy.bound6 hin.large hin.hn14,
    Ord6210.Legacy.bound7 hin.large hin.hn14,
    Ord7021.Legacy.bound9 hin.large hin.hn14,
    Ord6210.Legacy.bound9 hin.large hin.hn14,
    Ord6210.Legacy.bound10 hin.large hin.hn14,
    Ord6210.Legacy.bound11 hin.large hin.hn14,
    Ord6210.Legacy.bound12 hin.large hin.hn14,
    Ord6210.Legacy.bound13 hin.large hin.hn14,
    Ord7021.Legacy.bound14 hin.large hin.hn14,
    Ord6210.Legacy.bound18 hin.large hin.hn14,
    Ord6210.Legacy.bound19 hin.large hin.hn14,
    Ord0143.Legacy.bound1 hin.large hin.hn14,
    Ord1340.Legacy.bound73 hin.large hin.hn14,
    Ord7021.Legacy.bound18 hin.large hin.hn14,
    Ord6210.Legacy.bound22 hin.large hin.hn14,
    Ord0143.Legacy.bound2 hin.large hin.hn14,
    Ord6210.Legacy.bound26 hin.large hin.hn14,
    Ord6210.Legacy.bound27 hin.large hin.hn14,
    Ord6210.Legacy.bound28 hin.large hin.hn14,
    Ord6210.Legacy.bound30 hin.large hin.hn14,
    Ord6210.Legacy.bound32 hin.large hin.hn14,
    Ord0431.Legacy.bound5 hin.large hin.hn14,
    Ord6210.Legacy.bound46 hin.large hin.hn14,
    Ord0143.Legacy.bound3 hin.large hin.hn14,
    Ord0143.Legacy.bound4 hin.large hin.hn14,
    Ord0143.Legacy.bound5 hin.large hin.hn14,
    Ord0431.Legacy.bound8 hin.large hin.hn14,
    Ord1340.Legacy.bound99 hin.large hin.hn14,
    Ord7021.Legacy.bound41 hin.large hin.hn14,
    Ord0143.Legacy.bound6 hin.large hin.hn14,
    Ord0341.Legacy.bound5 hin.large hin.hn14,
    Ord0143.Legacy.bound7 hin.large hin.hn14,
    Ord7021.Legacy.bound47 hin.large hin.hn14,
    Ord6210.Legacy.bound65 hin.large hin.hn14,
    Ord6210.Legacy.bound68 hin.large hin.hn14,
    Ord6210.Legacy.bound69 hin.large hin.hn14,
    Ord6210.Legacy.bound77 hin.large hin.hn14,
    Ord0143.Legacy.bound8 hin.large hin.hn14,
    Ord6210.Legacy.bound87 hin.large hin.hn14,
    Ord6210.Legacy.bound88 hin.large hin.hn14,
    Ord0143.Legacy.bound9 hin.large hin.hn14,
    Ord6210.Legacy.bound96 hin.large hin.hn14,
    Ord6210.Legacy.bound98 hin.large hin.hn14,
    Ord0143.Legacy.bound10 hin.large hin.hn14,
    Ord6210.Legacy.bound105 hin.large hin.hn14,
    Ord6210.Legacy.bound118 hin.large hin.hn14,
    Ord0341.Legacy.bound14 hin.large hin.hn14,
    Ord6210.Legacy.bound130 hin.large hin.hn14,
    OrdRows.bound11 hin.large hin.hn14,
    OrdRows.bound16 hin.large hin.hn14,
    Ord6210.Triples.bound163 hin.large hin.hn14,
    Ord7021.Triples.bound104 hin.large hin.hn14,
    Ord7021.Triples.bound112 hin.large hin.hn14,
    Hk.corner_valid (v:=⟨579691,820750,0,785000⟩) FourPoint.EqualFloor.uniform_rank hin (by decide +kernel),
    Hk.corner_valid (v:=⟨519836,859000,0,785000⟩) FourPoint.EqualFloor.uniform_rank hin (by decide +kernel),
    Ord1340.Triples.bound104 hin.large hin.hn14,
    Ord1340.Triples.bound108 hin.large hin.hn14,
    Ord1340.Triples.bound117 hin.large hin.hn14,
    h25.h0,
    h25.h1,
    h25.h2,
    h25.h3,
    h25.h4,
    h25.h5,
    h25.h6,
    h25.h7,
    h25.h8,
    h25.h9,
    h25.h10,
    h25.h11,
    h25.h12,
    h25.h13,
    h25.h14,
    h25.h15, fun _ => trivial⟩

theorem valid_given {n : ℕ} {w : Quad} (hin : JointSlots.Input n w)
    (h25 : Ord0431.Pairs.Bounds n) (h : PolePrices (levels n)) :
    ProductTree.Valid table (levels n) := by
  intro v hv
  rw [← List.take_append_drop 86 table] at hv
  rcases List.mem_append.mp hv with hv | hv
  · exact first_bounds hin h25 v hv
  exact last_bounds h v hv

end Erdos699.Peaks.Eight.Ord0143
