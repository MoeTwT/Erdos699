module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 23 through 24 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair22 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,0,4,2,0,0,0,0⟩

private theorem row22_0 : band 6 pair22 0 52 = true := by decide +kernel
private theorem row22_52 : band 6 pair22 52 52 = true := by decide +kernel
private theorem row22_104 : band 6 pair22 104 52 = true := by decide +kernel
private theorem row22_156 : suffix 6 pair22 156 = true := by decide +kernel

private theorem row22 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,0,4,2,0,0,0,0⟩ = true :=
  checked_row (stitch row22_0 (stitch row22_52 (stitch row22_104 (row22_156))))

private def pair23 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨3,0,0,3,0,0,0,0⟩

private theorem row23_0 : band 6 pair23 0 52 = true := by decide +kernel
private theorem row23_52 : band 6 pair23 52 52 = true := by decide +kernel
private theorem row23_104 : band 6 pair23 104 52 = true := by decide +kernel
private theorem row23_156 : suffix 6 pair23 156 = true := by decide +kernel

private theorem row23 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨3,0,0,3,0,0,0,0⟩ = true :=
  checked_row (stitch row23_0 (stitch row23_52 (stitch row23_104 (row23_156))))

theorem batch6_11 :
    [⟨0,0,4,2,0,0,0,0⟩, ⟨3,0,0,3,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row22, row23, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
