module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 3 through 4 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair2 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,1,5,0,0,0,0,0⟩

private theorem row2_0 : band 6 pair2 0 52 = true := by decide +kernel
private theorem row2_52 : band 6 pair2 52 52 = true := by decide +kernel
private theorem row2_104 : band 6 pair2 104 52 = true := by decide +kernel
private theorem row2_156 : suffix 6 pair2 156 = true := by decide +kernel

private theorem row2 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,1,5,0,0,0,0,0⟩ = true :=
  checked_row (stitch row2_0 (stitch row2_52 (stitch row2_104 (row2_156))))

private def pair3 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,5,0,1,0,0,0,0⟩

private theorem row3_0 : band 6 pair3 0 52 = true := by decide +kernel
private theorem row3_52 : band 6 pair3 52 52 = true := by decide +kernel
private theorem row3_104 : band 6 pair3 104 52 = true := by decide +kernel
private theorem row3_156 : suffix 6 pair3 156 = true := by decide +kernel

private theorem row3 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,5,0,1,0,0,0,0⟩ = true :=
  checked_row (stitch row3_0 (stitch row3_52 (stitch row3_104 (row3_156))))

theorem batch6_01 :
    [⟨0,1,5,0,0,0,0,0⟩, ⟨0,5,0,1,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row2, row3, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
