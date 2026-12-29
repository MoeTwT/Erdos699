module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 41 through 42 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair40 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,1,0,5,0,0,0,0⟩

private theorem row40_0 : band 6 pair40 0 52 = true := by decide +kernel
private theorem row40_52 : band 6 pair40 52 52 = true := by decide +kernel
private theorem row40_104 : band 6 pair40 104 52 = true := by decide +kernel
private theorem row40_156 : suffix 6 pair40 156 = true := by decide +kernel

private theorem row40 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,1,0,5,0,0,0,0⟩ = true :=
  checked_row (stitch row40_0 (stitch row40_52 (stitch row40_104 (row40_156))))

private def pair41 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,0,1,5,0,0,0,0⟩

private theorem row41_0 : band 6 pair41 0 52 = true := by decide +kernel
private theorem row41_52 : band 6 pair41 52 52 = true := by decide +kernel
private theorem row41_104 : band 6 pair41 104 52 = true := by decide +kernel
private theorem row41_156 : suffix 6 pair41 156 = true := by decide +kernel

private theorem row41 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,0,1,5,0,0,0,0⟩ = true :=
  checked_row (stitch row41_0 (stitch row41_52 (stitch row41_104 (row41_156))))

theorem batch6_20 :
    [⟨0,1,0,5,0,0,0,0⟩, ⟨0,0,1,5,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row40, row41, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
