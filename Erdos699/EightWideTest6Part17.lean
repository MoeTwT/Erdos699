module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 35 through 36 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair34 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨1,1,0,4,0,0,0,0⟩

private theorem row34_0 : band 6 pair34 0 52 = true := by decide +kernel
private theorem row34_52 : band 6 pair34 52 52 = true := by decide +kernel
private theorem row34_104 : band 6 pair34 104 52 = true := by decide +kernel
private theorem row34_156 : suffix 6 pair34 156 = true := by decide +kernel

private theorem row34 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨1,1,0,4,0,0,0,0⟩ = true :=
  checked_row (stitch row34_0 (stitch row34_52 (stitch row34_104 (row34_156))))

private def pair35 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,2,0,4,0,0,0,0⟩

private theorem row35_0 : band 6 pair35 0 52 = true := by decide +kernel
private theorem row35_52 : band 6 pair35 52 52 = true := by decide +kernel
private theorem row35_104 : band 6 pair35 104 52 = true := by decide +kernel
private theorem row35_156 : suffix 6 pair35 156 = true := by decide +kernel

private theorem row35 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,2,0,4,0,0,0,0⟩ = true :=
  checked_row (stitch row35_0 (stitch row35_52 (stitch row35_104 (row35_156))))

theorem batch6_17 :
    [⟨1,1,0,4,0,0,0,0⟩, ⟨0,2,0,4,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row34, row35, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
