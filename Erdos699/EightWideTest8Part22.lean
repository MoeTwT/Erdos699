module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 67 through 69 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair66 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,2,0,5,0,0,0,0⟩

private theorem row66_0 : suffix 8 pair66 0 = true := by decide +kernel

private theorem row66 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,2,0,5,0,0,0,0⟩ = true :=
  checked_eight (row66_0)

private def pair67 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,3,0,5,0,0,0,0⟩

private theorem row67_0 : suffix 8 pair67 0 = true := by decide +kernel

private theorem row67 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,3,0,5,0,0,0,0⟩ = true :=
  checked_eight (row67_0)

private def pair68 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨2,0,1,5,0,0,0,0⟩

private theorem row68_0 : suffix 8 pair68 0 = true := by decide +kernel

private theorem row68 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨2,0,1,5,0,0,0,0⟩ = true :=
  checked_eight (row68_0)

theorem batch8_22 :
    [⟨1,2,0,5,0,0,0,0⟩, ⟨0,3,0,5,0,0,0,0⟩, ⟨2,0,1,5,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row66, row67, row68, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
