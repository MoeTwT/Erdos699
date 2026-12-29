module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 9 through 10 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair8 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,2,3,1,0,0,0,0⟩

private theorem row8_0 : band 6 pair8 0 52 = true := by decide +kernel
private theorem row8_52 : band 6 pair8 52 52 = true := by decide +kernel
private theorem row8_104 : band 6 pair8 104 52 = true := by decide +kernel
private theorem row8_156 : suffix 6 pair8 156 = true := by decide +kernel

private theorem row8 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,2,3,1,0,0,0,0⟩ = true :=
  checked_row (stitch row8_0 (stitch row8_52 (stitch row8_104 (row8_156))))

private def pair9 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨1,0,4,1,0,0,0,0⟩

private theorem row9_0 : band 6 pair9 0 52 = true := by decide +kernel
private theorem row9_52 : band 6 pair9 52 52 = true := by decide +kernel
private theorem row9_104 : band 6 pair9 104 52 = true := by decide +kernel
private theorem row9_156 : suffix 6 pair9 156 = true := by decide +kernel

private theorem row9 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨1,0,4,1,0,0,0,0⟩ = true :=
  checked_row (stitch row9_0 (stitch row9_52 (stitch row9_104 (row9_156))))

theorem batch6_04 :
    [⟨0,2,3,1,0,0,0,0⟩, ⟨1,0,4,1,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row8, row9, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
