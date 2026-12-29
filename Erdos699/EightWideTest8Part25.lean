module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 76 through 78 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair75 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,1,0,6,0,0,0,0⟩

private theorem row75_0 : suffix 8 pair75 0 = true := by decide +kernel

private theorem row75 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,1,0,6,0,0,0,0⟩ = true :=
  checked_eight (row75_0)

private def pair76 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,2,0,6,0,0,0,0⟩

private theorem row76_0 : suffix 8 pair76 0 = true := by decide +kernel

private theorem row76 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,2,0,6,0,0,0,0⟩ = true :=
  checked_eight (row76_0)

private def pair77 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,0,1,6,0,0,0,0⟩

private theorem row77_0 : suffix 8 pair77 0 = true := by decide +kernel

private theorem row77 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,0,1,6,0,0,0,0⟩ = true :=
  checked_eight (row77_0)

theorem batch8_25 :
    [⟨1,1,0,6,0,0,0,0⟩, ⟨0,2,0,6,0,0,0,0⟩, ⟨1,0,1,6,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row75, row76, row77, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
