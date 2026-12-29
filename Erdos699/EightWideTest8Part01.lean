module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 4 through 6 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair3 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,1,7,0,0,0,0,0⟩

private theorem row3_0 : suffix 8 pair3 0 = true := by decide +kernel

private theorem row3 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,1,7,0,0,0,0,0⟩ = true :=
  checked_eight (row3_0)

private def pair4 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,7,0,1,0,0,0,0⟩

private theorem row4_0 : suffix 8 pair4 0 = true := by decide +kernel

private theorem row4 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,7,0,1,0,0,0,0⟩ = true :=
  checked_eight (row4_0)

private def pair5 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,6,1,1,0,0,0,0⟩

private theorem row5_0 : suffix 8 pair5 0 = true := by decide +kernel

private theorem row5 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,6,1,1,0,0,0,0⟩ = true :=
  checked_eight (row5_0)

theorem batch8_01 :
    [⟨0,1,7,0,0,0,0,0⟩, ⟨0,7,0,1,0,0,0,0⟩, ⟨0,6,1,1,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row3, row4, row5, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
