module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 33 through 34 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair32 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,0,3,3,0,0,0,0⟩

private theorem row32_0 : band 6 pair32 0 52 = true := by decide +kernel
private theorem row32_52 : band 6 pair32 52 52 = true := by decide +kernel
private theorem row32_104 : band 6 pair32 104 52 = true := by decide +kernel
private theorem row32_156 : suffix 6 pair32 156 = true := by decide +kernel

private theorem row32 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,0,3,3,0,0,0,0⟩ = true :=
  checked_row (stitch row32_0 (stitch row32_52 (stitch row32_104 (row32_156))))

private def pair33 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨2,0,0,4,0,0,0,0⟩

private theorem row33_0 : band 6 pair33 0 52 = true := by decide +kernel
private theorem row33_52 : band 6 pair33 52 52 = true := by decide +kernel
private theorem row33_104 : band 6 pair33 104 52 = true := by decide +kernel
private theorem row33_156 : suffix 6 pair33 156 = true := by decide +kernel

private theorem row33 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨2,0,0,4,0,0,0,0⟩ = true :=
  checked_row (stitch row33_0 (stitch row33_52 (stitch row33_104 (row33_156))))

theorem batch6_16 :
    [⟨0,0,3,3,0,0,0,0⟩, ⟨2,0,0,4,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row32, row33, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
