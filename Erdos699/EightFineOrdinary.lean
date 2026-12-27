module

public import Erdos699.EightFineAPRows
public import Erdos699.EightFineLegacyRows
public import Erdos699.EightFinePairRows
public import Erdos699.EightSix2061Tree

/-!
# Combining the seventy-five estimates for position pattern 2061
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FineRows
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem ordinary_valid {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    ProductTree.Valid Six2061.ordinary (levels n) := by
  unfold ProductTree.Valid Six2061.ordinary
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨bound0 hn,
    bound1 hn,
    bound2 hn,
    bound3 hn,
    bound4 hn,
    bound5 hn,
    bound6 hn,
    bound7 hn,
    bound8 hn,
    bound9 hn,
    bound10 hn,
    bound11 hn,
    bound12 hn,
    bound13 hn,
    bound14 hn,
    bound15 hn,
    bound16 hn,
    bound17 hn,
    bound18 hn,
    bound19 hn,
    bound20 hn,
    bound21 hn,
    bound22 hn,
    bound23 hn,
    bound24 hn,
    bound25 hn,
    bound26 hn,
    bound27 hn,
    bound28 hn,
    bound29 hn,
    bound30 hn,
    bound31 hn,
    bound32 hn,
    bound33 hn,
    bound34 hn,
    bound35 hn,
    bound36 hn,
    bound37 hn,
    bound38 hn,
    bound39 hn,
    bound40 hn,
    bound41 hn,
    bound42 hn,
    bound43 hn,
    bound44 hn,
    bound45 hn,
    bound46 hn,
    bound47 hn,
    bound48 hn,
    bound49 hn,
    bound50 hn,
    bound51 hn,
    bound52 hn,
    bound53 hn,
    bound54 hn,
    bound55 hn,
    bound56 hn,
    bound57 hn,
    bound58 hn,
    bound59 hn,
    bound60 hn,
    bound61 hn,
    bound62 hn,
    bound63 hn,
    bound64 hn,
    bound65 hn,
    bound66 hn,
    bound67 hn,
    bound68 hn,
    bound69 hn,
    bound70 hn,
    bound71 hn,
    bound72 hn,
    bound73 hn,
    bound74 hn, fun _ => trivial⟩

end Erdos699.Peaks.Eight.FineRows
