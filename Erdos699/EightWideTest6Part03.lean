module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 7 through 8 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair6 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,3,2,1,0,0,0,0⟩

private theorem row6_0 : band 6 pair6 0 52 = true := by decide +kernel
private theorem row6_52 : band 6 pair6 52 52 = true := by decide +kernel
private theorem row6_104 : band 6 pair6 104 52 = true := by decide +kernel
private theorem row6_156 : suffix 6 pair6 156 = true := by decide +kernel

private theorem row6 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,3,2,1,0,0,0,0⟩ = true :=
  checked_row (stitch row6_0 (stitch row6_52 (stitch row6_104 (row6_156))))

private def pair7 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨1,1,3,1,0,0,0,0⟩

private theorem row7_0 : band 6 pair7 0 52 = true := by decide +kernel
private theorem row7_52 : band 6 pair7 52 52 = true := by decide +kernel
private theorem row7_104 : band 6 pair7 104 52 = true := by decide +kernel
private theorem row7_156 : suffix 6 pair7 156 = true := by decide +kernel

private theorem row7 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨1,1,3,1,0,0,0,0⟩ = true :=
  checked_row (stitch row7_0 (stitch row7_52 (stitch row7_104 (row7_156))))

theorem batch6_03 :
    [⟨0,3,2,1,0,0,0,0⟩, ⟨1,1,3,1,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row6, row7, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
