module

public import Erdos699.EightHkCorners0341
public import Erdos699.EightEqLegacy7021A
public import Erdos699.EightEqLegacy7021B
public import Erdos699.EightEqTriple7021
public import Erdos699.EightHk25Inputs
public import Erdos699.EightFreshRows35
public import Erdos699.EightFreshRows57
public import Erdos699.EightOrd0341Legacy
public import Erdos699.EightOrd0431Legacy
public import Erdos699.EightOrd1340Legacy
public import Erdos699.EightOrd1340Triple
public import Erdos699.EightOrd6210Legacy0
public import Erdos699.EightOrd6210Legacy1
public import Erdos699.EightOrd6210Legacy2
public import Erdos699.EightOrd6210Legacy3

/-!
# Initial estimates for the order 0341

Combining these 96 truncated inequalities with the determinant bounds
certifies every row used in the decision tree.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341
open Nine Nine.Combine Hk

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 1000000000

theorem first_bounds {n : ℕ} {w : Quad} (hin : JointSlots.Input n w)
    (h25 : Ord0431.Pairs.Bounds n) :
    ProductTree.Valid (table.take 96) (levels n) := by
  unfold ProductTree.Valid table
  simp only [List.take_succ_cons, List.take_zero, List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Ord1340.Legacy.bound50 hin.large hin.hn14,
    Ord7021.Legacy.bound0 hin.large hin.hn14,
    Ord6210.Legacy.bound0 hin.large hin.hn14,
    Ord1340.Legacy.bound53 hin.large hin.hn14,
    Ord6210.Legacy.bound2 hin.large hin.hn14,
    Ord1340.Legacy.bound55 hin.large hin.hn14,
    Ord1340.Legacy.bound56 hin.large hin.hn14,
    Ord1340.Legacy.bound57 hin.large hin.hn14,
    Ord6210.Legacy.bound3 hin.large hin.hn14,
    Ord6210.Legacy.bound5 hin.large hin.hn14,
    Ord7021.Legacy.bound6 hin.large hin.hn14,
    Ord6210.Legacy.bound7 hin.large hin.hn14,
    Ord6210.Legacy.bound8 hin.large hin.hn14,
    Ord7021.Legacy.bound9 hin.large hin.hn14,
    Ord0341.Legacy.bound0 hin.large hin.hn14,
    Ord0431.Legacy.bound2 hin.large hin.hn14,
    Ord6210.Legacy.bound11 hin.large hin.hn14,
    Ord6210.Legacy.bound12 hin.large hin.hn14,
    Ord6210.Legacy.bound13 hin.large hin.hn14,
    Ord7021.Legacy.bound14 hin.large hin.hn14,
    Ord6210.Legacy.bound18 hin.large hin.hn14,
    Ord6210.Legacy.bound19 hin.large hin.hn14,
    Ord1340.Legacy.bound73 hin.large hin.hn14,
    Ord7021.Legacy.bound18 hin.large hin.hn14,
    Ord6210.Legacy.bound23 hin.large hin.hn14,
    Ord6210.Legacy.bound24 hin.large hin.hn14,
    Ord7021.Legacy.bound23 hin.large hin.hn14,
    Ord6210.Legacy.bound26 hin.large hin.hn14,
    Ord6210.Legacy.bound29 hin.large hin.hn14,
    Ord6210.Legacy.bound30 hin.large hin.hn14,
    Ord6210.Legacy.bound32 hin.large hin.hn14,
    Ord6210.Legacy.bound33 hin.large hin.hn14,
    Ord0341.Legacy.bound1 hin.large hin.hn14,
    Ord6210.Legacy.bound35 hin.large hin.hn14,
    Ord1340.Legacy.bound85 hin.large hin.hn14,
    Ord0341.Legacy.bound2 hin.large hin.hn14,
    Ord1340.Legacy.bound92 hin.large hin.hn14,
    Ord0431.Legacy.bound6 hin.large hin.hn14,
    Ord7021.Legacy.bound37 hin.large hin.hn14,
    Ord6210.Legacy.bound46 hin.large hin.hn14,
    Ord6210.Legacy.bound47 hin.large hin.hn14,
    Ord6210.Legacy.bound48 hin.large hin.hn14,
    Ord6210.Legacy.bound51 hin.large hin.hn14,
    Ord0341.Legacy.bound3 hin.large hin.hn14,
    Ord0431.Legacy.bound9 hin.large hin.hn14,
    Ord0431.Legacy.bound10 hin.large hin.hn14,
    Ord0341.Legacy.bound4 hin.large hin.hn14,
    Ord0341.Legacy.bound5 hin.large hin.hn14,
    Ord1340.Legacy.bound102 hin.large hin.hn14,
    Ord0341.Legacy.bound6 hin.large hin.hn14,
    Ord0341.Legacy.bound7 hin.large hin.hn14,
    Ord6210.Legacy.bound59 hin.large hin.hn14,
    Ord6210.Legacy.bound60 hin.large hin.hn14,
    Ord6210.Legacy.bound64 hin.large hin.hn14,
    Ord1340.Legacy.bound49 hin.large hin.hn14,
    Ord0341.Legacy.bound8 hin.large hin.hn14,
    Ord6210.Legacy.bound69 hin.large hin.hn14,
    Ord0341.Legacy.bound9 hin.large hin.hn14,
    Ord6210.Legacy.bound75 hin.large hin.hn14,
    Ord0341.Legacy.bound10 hin.large hin.hn14,
    Ord6210.Legacy.bound81 hin.large hin.hn14,
    Ord0341.Legacy.bound11 hin.large hin.hn14,
    Ord0341.Legacy.bound12 hin.large hin.hn14,
    Ord6210.Legacy.bound88 hin.large hin.hn14,
    Ord0341.Legacy.bound13 hin.large hin.hn14,
    Ord6210.Legacy.bound96 hin.large hin.hn14,
    Ord6210.Legacy.bound98 hin.large hin.hn14,
    Ord6210.Legacy.bound105 hin.large hin.hn14,
    Ord6210.Legacy.bound124 hin.large hin.hn14,
    Ord0341.Legacy.bound14 hin.large hin.hn14,
    Ord6210.Legacy.bound130 hin.large hin.hn14,
    OrdRows.bound1 hin.large hin.hn14,
    OrdRows.bound11 hin.large hin.hn14,
    OrdRows.bound17 hin.large hin.hn14,
    OrdRows.bound18 hin.large hin.hn14,
    Ord7021.Triples.bound105 hin.large hin.hn14,
    Ord7021.Triples.bound111 hin.large hin.hn14,
    Ord7021.Triples.bound112 hin.large hin.hn14,
    Ord1340.Triples.bound105 hin.large hin.hn14,
    Ord1340.Triples.bound109 hin.large hin.hn14,
    Ord1340.Triples.bound117 hin.large hin.hn14,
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
  rw [← List.take_append_drop 96 table] at hv
  rcases List.mem_append.mp hv with hv | hv
  · exact first_bounds hin h25 v hv
  exact last_bounds h v hv

end Erdos699.Peaks.Eight.Ord0341
