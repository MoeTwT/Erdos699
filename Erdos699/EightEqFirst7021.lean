module

public import Erdos699.EightEqTree7021
public import Erdos699.EightEqLegacy7021A
public import Erdos699.EightEqLegacy7021B
public import Erdos699.EightOrd6210Legacy0
public import Erdos699.EightOrd6210Legacy1
public import Erdos699.EightOrd6210Legacy2
public import Erdos699.EightOrd6210Legacy3

/-!
# Initial position-independent inequalities for the order 7021
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord7021
open Slots Nine Nine.Combine ProductTree

set_option maxHeartbeats 9000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000000

theorem first_bounds {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    ProductTree.Valid (table.take 90) (levels n) := by
  unfold ProductTree.Valid table
  simp only [List.take_succ_cons, List.take_zero, List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Legacy.bound0 hn hn14,
    Ord6210.Legacy.bound0 hn hn14,
    Ord6210.Legacy.bound1 hn hn14,
    Ord6210.Legacy.bound2 hn hn14,
    Ord6210.Legacy.bound3 hn hn14,
    Ord6210.Legacy.bound5 hn hn14,
    Legacy.bound6 hn hn14,
    Ord6210.Legacy.bound7 hn hn14,
    Legacy.bound8 hn hn14,
    Legacy.bound9 hn hn14,
    Ord6210.Legacy.bound11 hn hn14,
    Ord6210.Legacy.bound12 hn hn14,
    Ord6210.Legacy.bound13 hn hn14,
    Ord6210.Legacy.bound14 hn hn14,
    Legacy.bound14 hn hn14,
    Ord6210.Legacy.bound19 hn hn14,
    Ord6210.Legacy.bound20 hn hn14,
    Legacy.bound17 hn hn14,
    Legacy.bound18 hn hn14,
    Ord6210.Legacy.bound21 hn hn14,
    Legacy.bound20 hn hn14,
    Ord6210.Legacy.bound23 hn hn14,
    Ord6210.Legacy.bound24 hn hn14,
    Legacy.bound23 hn hn14,
    Ord6210.Legacy.bound25 hn hn14,
    Ord6210.Legacy.bound26 hn hn14,
    Ord6210.Legacy.bound27 hn hn14,
    Ord6210.Legacy.bound30 hn hn14,
    Ord6210.Legacy.bound32 hn hn14,
    Ord6210.Legacy.bound34 hn hn14,
    Ord6210.Legacy.bound37 hn hn14,
    Ord6210.Legacy.bound38 hn hn14,
    Ord6210.Legacy.bound39 hn hn14,
    Ord6210.Legacy.bound40 hn hn14,
    Ord6210.Legacy.bound42 hn hn14,
    Ord6210.Legacy.bound44 hn hn14,
    Ord6210.Legacy.bound45 hn hn14,
    Legacy.bound37 hn hn14,
    Legacy.bound38 hn hn14,
    Ord6210.Legacy.bound49 hn hn14,
    Ord6210.Legacy.bound51 hn hn14,
    Legacy.bound41 hn hn14,
    Legacy.bound42 hn hn14,
    Ord6210.Legacy.bound54 hn hn14,
    Ord6210.Legacy.bound55 hn hn14,
    Ord6210.Legacy.bound58 hn hn14,
    Legacy.bound46 hn hn14,
    Legacy.bound47 hn hn14,
    Ord6210.Legacy.bound60 hn hn14,
    Ord6210.Legacy.bound61 hn hn14,
    Ord6210.Legacy.bound63 hn hn14,
    Ord6210.Legacy.bound64 hn hn14,
    Ord6210.Legacy.bound65 hn hn14,
    Ord6210.Legacy.bound66 hn hn14,
    Ord6210.Legacy.bound67 hn hn14,
    Legacy.bound55 hn hn14,
    Legacy.bound56 hn hn14,
    Legacy.bound57 hn hn14,
    Legacy.bound58 hn hn14,
    Ord6210.Legacy.bound69 hn hn14,
    Ord6210.Legacy.bound70 hn hn14,
    Ord6210.Legacy.bound71 hn hn14,
    Legacy.bound62 hn hn14,
    Ord6210.Legacy.bound76 hn hn14,
    Ord6210.Legacy.bound78 hn hn14,
    Ord6210.Legacy.bound79 hn hn14,
    Ord6210.Legacy.bound80 hn hn14,
    Ord6210.Legacy.bound81 hn hn14,
    Ord6210.Legacy.bound83 hn hn14,
    Legacy.bound69 hn hn14,
    Legacy.bound70 hn hn14,
    Ord6210.Legacy.bound84 hn hn14,
    Ord6210.Legacy.bound85 hn hn14,
    Legacy.bound73 hn hn14,
    Ord6210.Legacy.bound87 hn hn14,
    Legacy.bound75 hn hn14,
    Legacy.bound76 hn hn14,
    Legacy.bound77 hn hn14,
    Ord6210.Legacy.bound96 hn hn14,
    Ord6210.Legacy.bound98 hn hn14,
    Ord6210.Legacy.bound105 hn hn14,
    Legacy.bound81 hn hn14,
    Legacy.bound82 hn hn14,
    Ord6210.Legacy.bound110 hn hn14,
    Ord6210.Legacy.bound111 hn hn14,
    Ord6210.Legacy.bound116 hn hn14,
    Ord6210.Legacy.bound120 hn hn14,
    Legacy.bound87 hn hn14,
    Ord6210.Legacy.bound130 hn hn14,
    Ord6210.Legacy.bound131 hn hn14, fun _ => trivial⟩

end Erdos699.Peaks.Eight.Ord7021
