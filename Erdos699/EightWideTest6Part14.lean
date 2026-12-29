module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 29 through 30 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair28 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨1,1,1,3,0,0,0,0⟩

private theorem row28_0 : band 6 pair28 0 52 = true := by decide +kernel
private theorem row28_52 : band 6 pair28 52 52 = true := by decide +kernel
private theorem row28_104 : band 6 pair28 104 52 = true := by decide +kernel
private theorem row28_156 : suffix 6 pair28 156 = true := by decide +kernel

private theorem row28 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨1,1,1,3,0,0,0,0⟩ = true :=
  checked_row (stitch row28_0 (stitch row28_52 (stitch row28_104 (row28_156))))

private def pair29 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,2,1,3,0,0,0,0⟩

private theorem row29_0 : band 6 pair29 0 52 = true := by decide +kernel
private theorem row29_52 : band 6 pair29 52 52 = true := by decide +kernel
private theorem row29_104 : band 6 pair29 104 52 = true := by decide +kernel
private theorem row29_156 : suffix 6 pair29 156 = true := by decide +kernel

private theorem row29 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,2,1,3,0,0,0,0⟩ = true :=
  checked_row (stitch row29_0 (stitch row29_52 (stitch row29_104 (row29_156))))

theorem batch6_14 :
    [⟨1,1,1,3,0,0,0,0⟩, ⟨0,2,1,3,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row28, row29, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
