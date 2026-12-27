module

public import Erdos699.EightCommonPairs
public import Erdos699.EightCommonTriples
public import Erdos699.EightSeven2071Midpoint
public import Erdos699.EightSeven2071Rows
public import Erdos699.EightSeven2071Square
public import Erdos699.EightSeven2071Tree

/-!
# Combining all estimates for the order 2071
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Seven2071
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem valid {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    ProductTree.Valid table (levels n) := by
  unfold ProductTree.Valid table
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Rows.valid0 hn,
    Rows.valid1 hn,
    Rows.valid2 hn,
    Rows.valid3 hn,
    Rows.valid4 hn,
    Rows.valid5 hn,
    Rows.valid6 hn,
    Rows.valid7 hn,
    Rows.valid8 hn,
    Rows.valid9 hn,
    Rows.valid10 hn,
    Rows.valid11 hn,
    Rows.valid12 hn,
    Rows.valid13 hn,
    Rows.valid14 hn,
    Rows.valid15 hn,
    Rows.valid16 hn,
    Rows.valid17 hn,
    Rows.valid18 hn,
    Rows.valid19 hn,
    Rows.valid20 hn,
    Rows.valid21 hn,
    Rows.valid22 hn,
    Rows.valid23 hn,
    Rows.valid24 hn,
    Rows.valid25 hn,
    Rows.valid26 hn,
    Rows.valid27 hn,
    Rows.valid28 hn,
    Rows.valid29 hn,
    Rows.valid30 hn,
    Rows.valid31 hn,
    Rows.valid32 hn,
    Rows.valid33 hn,
    Rows.valid34 hn,
    Rows.valid35 hn,
    Rows.valid36 hn,
    Rows.valid37 hn,
    Rows.valid38 hn,
    Rows.valid39 hn,
    Rows.valid40 hn,
    Rows.valid41 hn,
    Rows.valid42 hn,
    Rows.valid43 hn,
    Rows.valid44 hn,
    Rows.valid45 hn,
    Rows.valid46 hn,
    Rows.valid47 hn,
    Rows.valid48 hn,
    Rows.valid49 hn,
    Rows.valid50 hn,
    Rows.valid51 hn,
    Rows.valid52 hn,
    Rows.valid53 hn,
    Rows.valid54 hn,
    Rows.valid55 hn,
    Rows.valid56 hn,
    Rows.valid57 hn,
    Rows.valid58 hn,
    Rows.valid59 hn,
    Rows.valid60 hn,
    Rows.valid61 hn,
    Rows.valid62 hn,
    Rows.valid63 hn,
    Rows.valid64 hn,
    Rows.valid65 hn,
    Rows.valid66 hn,
    Rows.valid67 hn,
    Rows.valid68 hn,
    Rows.valid69 hn,
    Rows.valid70 hn,
    Rows.valid71 hn,
    Rows.valid72 hn,
    Rows.valid73 hn,
    Rows.valid74 hn,
    Rows.valid75 hn,
    Rows.valid76 hn,
    Rows.valid77 hn,
    Rows.valid78 hn,
    Rows.valid79 hn,
    Rows.valid80 hn,
    Rows.valid81 hn,
    Rows.valid82 hn,
    Rows.valid83 hn,
    Rows.valid84 hn,
    Rows.valid85 hn,
    Rows.valid86 hn,
    Rows.valid87 hn,
    Rows.valid88 hn,
    Rows.valid89 hn,
    Rows.valid90 hn,
    CommonPairs.bound0 hn.large hn.hn14,
    CommonPairs.bound4 hn.large hn.hn14,
    CommonPairs.bound16 hn.large hn.hn14,
    CommonPairs.bound37 hn.large hn.hn14,
    CommonPairs.bound65 hn.large hn.hn14,
    CommonPairs.bound69 hn.large hn.hn14,
    CommonPairs.bound85 hn.large hn.hn14,
    CommonPairs.bound87 hn.large hn.hn14,
    CommonPairs.bound138 hn.large hn.hn14,
    CommonTriples.bound261 hn.large hn.hn14,
    CommonTriples.bound265 hn.large hn.hn14,
    CommonTriples.bound275 hn.large hn.hn14, fun _ => trivial⟩

theorem bound {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    Quad.dot ⟨125,155,48,138⟩ (levels n) < 343998800 :=
  upper ((show 9 ≤ 14 by decide).trans hn.hn14) (valid hn)

end Erdos699.Peaks.Eight.Seven2071
