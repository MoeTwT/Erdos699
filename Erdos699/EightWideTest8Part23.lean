module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 70 through 72 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair69 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,1,1,5,0,0,0,0⟩

private theorem row69_0 : suffix 8 pair69 0 = true := by decide +kernel

private theorem row69 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,1,1,5,0,0,0,0⟩ = true :=
  checked_eight (row69_0)

private def pair70 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,2,1,5,0,0,0,0⟩

private theorem row70_0 : suffix 8 pair70 0 = true := by decide +kernel

private theorem row70 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,2,1,5,0,0,0,0⟩ = true :=
  checked_eight (row70_0)

private def pair71 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,0,2,5,0,0,0,0⟩

private theorem row71_0 : suffix 8 pair71 0 = true := by decide +kernel

private theorem row71 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,0,2,5,0,0,0,0⟩ = true :=
  checked_eight (row71_0)

theorem batch8_23 :
    [⟨1,1,1,5,0,0,0,0⟩, ⟨0,2,1,5,0,0,0,0⟩, ⟨1,0,2,5,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row69, row70, row71, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
