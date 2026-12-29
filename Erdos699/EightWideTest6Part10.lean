module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 21 through 22 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair20 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨1,0,3,2,0,0,0,0⟩

private theorem row20_0 : band 6 pair20 0 52 = true := by decide +kernel
private theorem row20_52 : band 6 pair20 52 52 = true := by decide +kernel
private theorem row20_104 : band 6 pair20 104 52 = true := by decide +kernel
private theorem row20_156 : suffix 6 pair20 156 = true := by decide +kernel

private theorem row20 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨1,0,3,2,0,0,0,0⟩ = true :=
  checked_row (stitch row20_0 (stitch row20_52 (stitch row20_104 (row20_156))))

private def pair21 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,1,3,2,0,0,0,0⟩

private theorem row21_0 : band 6 pair21 0 52 = true := by decide +kernel
private theorem row21_52 : band 6 pair21 52 52 = true := by decide +kernel
private theorem row21_104 : band 6 pair21 104 52 = true := by decide +kernel
private theorem row21_156 : suffix 6 pair21 156 = true := by decide +kernel

private theorem row21 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,1,3,2,0,0,0,0⟩ = true :=
  checked_row (stitch row21_0 (stitch row21_52 (stitch row21_104 (row21_156))))

theorem batch6_10 :
    [⟨1,0,3,2,0,0,0,0⟩, ⟨0,1,3,2,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row20, row21, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
