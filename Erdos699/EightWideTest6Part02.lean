module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 5 through 6 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair4 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,4,1,1,0,0,0,0⟩

private theorem row4_0 : band 6 pair4 0 52 = true := by decide +kernel
private theorem row4_52 : band 6 pair4 52 52 = true := by decide +kernel
private theorem row4_104 : band 6 pair4 104 52 = true := by decide +kernel
private theorem row4_156 : suffix 6 pair4 156 = true := by decide +kernel

private theorem row4 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,4,1,1,0,0,0,0⟩ = true :=
  checked_row (stitch row4_0 (stitch row4_52 (stitch row4_104 (row4_156))))

private def pair5 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨1,2,2,1,0,0,0,0⟩

private theorem row5_0 : band 6 pair5 0 52 = true := by decide +kernel
private theorem row5_52 : band 6 pair5 52 52 = true := by decide +kernel
private theorem row5_104 : band 6 pair5 104 52 = true := by decide +kernel
private theorem row5_156 : suffix 6 pair5 156 = true := by decide +kernel

private theorem row5 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨1,2,2,1,0,0,0,0⟩ = true :=
  checked_row (stitch row5_0 (stitch row5_52 (stitch row5_104 (row5_156))))

theorem batch6_02 :
    [⟨0,4,1,1,0,0,0,0⟩, ⟨1,2,2,1,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row4, row5, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
