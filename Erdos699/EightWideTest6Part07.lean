module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 15 through 16 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair14 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨2,1,1,2,0,0,0,0⟩

private theorem row14_0 : band 6 pair14 0 52 = true := by decide +kernel
private theorem row14_52 : band 6 pair14 52 52 = true := by decide +kernel
private theorem row14_104 : band 6 pair14 104 52 = true := by decide +kernel
private theorem row14_156 : suffix 6 pair14 156 = true := by decide +kernel

private theorem row14 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨2,1,1,2,0,0,0,0⟩ = true :=
  checked_row (stitch row14_0 (stitch row14_52 (stitch row14_104 (row14_156))))

private def pair15 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨1,2,1,2,0,0,0,0⟩

private theorem row15_0 : band 6 pair15 0 52 = true := by decide +kernel
private theorem row15_52 : band 6 pair15 52 52 = true := by decide +kernel
private theorem row15_104 : band 6 pair15 104 52 = true := by decide +kernel
private theorem row15_156 : suffix 6 pair15 156 = true := by decide +kernel

private theorem row15 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨1,2,1,2,0,0,0,0⟩ = true :=
  checked_row (stitch row15_0 (stitch row15_52 (stitch row15_104 (row15_156))))

theorem batch6_07 :
    [⟨2,1,1,2,0,0,0,0⟩, ⟨1,2,1,2,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row14, row15, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
