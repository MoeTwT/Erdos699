module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 1 through 2 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair0 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,3,3,0,0,0,0,0⟩

private theorem row0_0 : band 6 pair0 0 52 = true := by decide +kernel
private theorem row0_52 : band 6 pair0 52 52 = true := by decide +kernel
private theorem row0_104 : band 6 pair0 104 52 = true := by decide +kernel
private theorem row0_156 : suffix 6 pair0 156 = true := by decide +kernel

private theorem row0 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,3,3,0,0,0,0,0⟩ = true :=
  checked_row (stitch row0_0 (stitch row0_52 (stitch row0_104 (row0_156))))

private def pair1 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,2,4,0,0,0,0,0⟩

private theorem row1_0 : band 6 pair1 0 52 = true := by decide +kernel
private theorem row1_52 : band 6 pair1 52 52 = true := by decide +kernel
private theorem row1_104 : band 6 pair1 104 52 = true := by decide +kernel
private theorem row1_156 : suffix 6 pair1 156 = true := by decide +kernel

private theorem row1 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,2,4,0,0,0,0,0⟩ = true :=
  checked_row (stitch row1_0 (stitch row1_52 (stitch row1_104 (row1_156))))

theorem batch6_00 :
    [⟨0,3,3,0,0,0,0,0⟩, ⟨0,2,4,0,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row0, row1, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
