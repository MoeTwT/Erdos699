module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 13 through 14 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair12 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨1,3,0,2,0,0,0,0⟩

private theorem row12_0 : band 6 pair12 0 52 = true := by decide +kernel
private theorem row12_52 : band 6 pair12 52 52 = true := by decide +kernel
private theorem row12_104 : band 6 pair12 104 52 = true := by decide +kernel
private theorem row12_156 : suffix 6 pair12 156 = true := by decide +kernel

private theorem row12 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨1,3,0,2,0,0,0,0⟩ = true :=
  checked_row (stitch row12_0 (stitch row12_52 (stitch row12_104 (row12_156))))

private def pair13 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,4,0,2,0,0,0,0⟩

private theorem row13_0 : band 6 pair13 0 52 = true := by decide +kernel
private theorem row13_52 : band 6 pair13 52 52 = true := by decide +kernel
private theorem row13_104 : band 6 pair13 104 52 = true := by decide +kernel
private theorem row13_156 : suffix 6 pair13 156 = true := by decide +kernel

private theorem row13 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,4,0,2,0,0,0,0⟩ = true :=
  checked_row (stitch row13_0 (stitch row13_52 (stitch row13_104 (row13_156))))

theorem batch6_06 :
    [⟨1,3,0,2,0,0,0,0⟩, ⟨0,4,0,2,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row12, row13, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
