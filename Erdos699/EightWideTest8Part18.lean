module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 55 through 57 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair54 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨3,0,1,4,0,0,0,0⟩

private theorem row54_0 : band 8 pair54 0 327 = true := by decide +kernel
private theorem row54_327 : suffix 8 pair54 327 = true := by decide +kernel

private theorem row54 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨3,0,1,4,0,0,0,0⟩ = true :=
  checked_eight (stitch row54_0 (row54_327))

private def pair55 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨2,1,1,4,0,0,0,0⟩

private theorem row55_0 : suffix 8 pair55 0 = true := by decide +kernel

private theorem row55 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨2,1,1,4,0,0,0,0⟩ = true :=
  checked_eight (row55_0)

private def pair56 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,2,1,4,0,0,0,0⟩

private theorem row56_0 : suffix 8 pair56 0 = true := by decide +kernel

private theorem row56 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,2,1,4,0,0,0,0⟩ = true :=
  checked_eight (row56_0)

theorem batch8_18 :
    [⟨3,0,1,4,0,0,0,0⟩, ⟨2,1,1,4,0,0,0,0⟩, ⟨1,2,1,4,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row54, row55, row56, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
