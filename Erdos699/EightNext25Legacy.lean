module

public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightEqLegacy7021A
public import Erdos699.EightEqTriple7021
public import Erdos699.EightFreshRows57
public import Erdos699.EightHk25Inputs
public import Erdos699.EightNext25Tree
public import Erdos699.EightOrd0143Legacy
public import Erdos699.EightOrd0341Legacy
public import Erdos699.EightOrd0431Legacy
public import Erdos699.EightOrd1340Legacy
public import Erdos699.EightOrd6210Legacy0
public import Erdos699.EightOrd6210Legacy1
public import Erdos699.EightOrd6210Legacy2
public import Erdos699.EightOrd6210Legacy3

/-!
# Earlier row estimates used in the box certificate for 0413
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0413
open Nine Nine.Combine Hk

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

set_option exponentiation.threshold 1000000000

private theorem edge27 {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    (Row.mk ⟨1,0,1,0⟩ ⟨720113,0,794566,0⟩ 1514679).holds (levels n) := by
  have h := Grid.edge hin.large hin.hn14 (p:=2) (q:=5) (u:=720112) (v:=794565)
    (by decide) (by decide) (by decide +kernel)
  clear hin
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem edge29 {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    (Row.mk ⟨1,0,1,0⟩ ⟨699111,0,848900,0⟩ 1548011).holds (levels n) := by
  have h := Grid.edge hin.large hin.hn14 (p:=2) (q:=5) (u:=699110) (v:=848899)
    (by decide) (by decide) (by decide +kernel)
  clear hin
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

theorem legacy_valid {n : ℕ} {w : Quad} (hin : JointSlots.Input n w)
    (hp : Ord0431.Pairs.Bounds n) : ProductTree.Valid legacyRows (levels n) := by
  unfold ProductTree.Valid legacyRows
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Ord6210.Legacy.bound0 hin.large hin.hn14,
    Ord6210.Legacy.bound2 hin.large hin.hn14,
    Ord6210.Legacy.bound3 hin.large hin.hn14,
    Ord6210.Legacy.bound4 hin.large hin.hn14,
    Ord6210.Legacy.bound5 hin.large hin.hn14,
    Ord7021.Legacy.bound8 hin.large hin.hn14,
    Ord6210.Legacy.bound13 hin.large hin.hn14,
    Ord1340.Legacy.bound69 hin.large hin.hn14,
    Ord7021.Legacy.bound14 hin.large hin.hn14,
    Ord6210.Legacy.bound18 hin.large hin.hn14,
    Ord6210.Legacy.bound19 hin.large hin.hn14,
    Ord1340.Legacy.bound73 hin.large hin.hn14,
    Ord7021.Legacy.bound18 hin.large hin.hn14,
    Ord6210.Legacy.bound21 hin.large hin.hn14,
    Ord0143.Legacy.bound2 hin.large hin.hn14,
    Ord6210.Legacy.bound24 hin.large hin.hn14,
    Ord6210.Legacy.bound26 hin.large hin.hn14,
    Ord6210.Legacy.bound28 hin.large hin.hn14,
    Ord0431.Legacy.bound5 hin.large hin.hn14,
    Ord6210.Legacy.bound35 hin.large hin.hn14,
    Ord6210.Legacy.bound43 hin.large hin.hn14,
    Ord6210.Legacy.bound46 hin.large hin.hn14,
    Ord6210.Legacy.bound50 hin.large hin.hn14,
    Ord6210.Legacy.bound51 hin.large hin.hn14,
    Ord0341.Legacy.bound6 hin.large hin.hn14,
    Ord6210.Legacy.bound69 hin.large hin.hn14,
    Ord6210.Legacy.bound130 hin.large hin.hn14,
    edge27 hin,
    Ord6210.Legacy.bound131 hin.large hin.hn14,
    edge29 hin,
    OrdRows.bound12 hin.large hin.hn14,
    Ord7021.Triples.bound104 hin.large hin.hn14,
    hp.h11,
    hp.h2,
    hp.h8,
    hp.h1,
    hp.h15,
    hp.h6,
    hp.h7,
    hp.h4,
    Ord1340.Legacy.bound53 hin.large hin.hn14,
    hp.h13,
    hp.h0,
    Ord0431.Legacy.bound1 hin.large hin.hn14,
    Ord6210.Legacy.bound30 hin.large hin.hn14, fun _ => trivial⟩

end Erdos699.Peaks.Eight.Ord0413
