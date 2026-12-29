module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 31 through 32 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair30 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨1,0,2,3,0,0,0,0⟩

private theorem row30_0 : band 6 pair30 0 52 = true := by decide +kernel
private theorem row30_52 : band 6 pair30 52 52 = true := by decide +kernel
private theorem row30_104 : band 6 pair30 104 52 = true := by decide +kernel
private theorem row30_156 : suffix 6 pair30 156 = true := by decide +kernel

private theorem row30 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨1,0,2,3,0,0,0,0⟩ = true :=
  checked_row (stitch row30_0 (stitch row30_52 (stitch row30_104 (row30_156))))

private def pair31 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,1,2,3,0,0,0,0⟩

private theorem row31_0 : band 6 pair31 0 52 = true := by decide +kernel
private theorem row31_52 : band 6 pair31 52 52 = true := by decide +kernel
private theorem row31_104 : band 6 pair31 104 52 = true := by decide +kernel
private theorem row31_156 : suffix 6 pair31 156 = true := by decide +kernel

private theorem row31 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,1,2,3,0,0,0,0⟩ = true :=
  checked_row (stitch row31_0 (stitch row31_52 (stitch row31_104 (row31_156))))

theorem batch6_15 :
    [⟨1,0,2,3,0,0,0,0⟩, ⟨0,1,2,3,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row30, row31, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
