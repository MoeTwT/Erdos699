module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 1 through 3 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair0 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,4,4,0,0,0,0,0⟩

private theorem row0_0 : band 8 pair0 0 331 = true := by decide +kernel
private theorem row0_331 : suffix 8 pair0 331 = true := by decide +kernel

private theorem row0 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,4,4,0,0,0,0,0⟩ = true :=
  checked_eight (stitch row0_0 (row0_331))

private def pair1 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,3,5,0,0,0,0,0⟩

private theorem row1_0 : band 8 pair1 0 380 = true := by decide +kernel
private theorem row1_380 : suffix 8 pair1 380 = true := by decide +kernel

private theorem row1 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,3,5,0,0,0,0,0⟩ = true :=
  checked_eight (stitch row1_0 (row1_380))

private def pair2 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,2,6,0,0,0,0,0⟩

private theorem row2_0 : suffix 8 pair2 0 = true := by decide +kernel

private theorem row2 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,2,6,0,0,0,0,0⟩ = true :=
  checked_eight (row2_0)

theorem batch8_00 :
    [⟨0,4,4,0,0,0,0,0⟩, ⟨0,3,5,0,0,0,0,0⟩, ⟨0,2,6,0,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row0, row1, row2, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
