module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 82 through 83 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair81 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,1,0,7,0,0,0,0⟩

private theorem row81_0 : suffix 8 pair81 0 = true := by decide +kernel

private theorem row81 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,1,0,7,0,0,0,0⟩ = true :=
  checked_eight (row81_0)

private def pair82 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,0,1,7,0,0,0,0⟩

private theorem row82_0 : suffix 8 pair82 0 = true := by decide +kernel

private theorem row82 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,0,1,7,0,0,0,0⟩ = true :=
  checked_eight (row82_0)

theorem batch8_27 :
    [⟨0,1,0,7,0,0,0,0⟩, ⟨0,0,1,7,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row81, row82, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
