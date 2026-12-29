module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 64 through 66 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair63 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,0,4,4,0,0,0,0⟩

private theorem row63_0 : suffix 8 pair63 0 = true := by decide +kernel

private theorem row63 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,0,4,4,0,0,0,0⟩ = true :=
  checked_eight (row63_0)

private def pair64 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨3,0,0,5,0,0,0,0⟩

private theorem row64_0 : suffix 8 pair64 0 = true := by decide +kernel

private theorem row64 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨3,0,0,5,0,0,0,0⟩ = true :=
  checked_eight (row64_0)

private def pair65 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨2,1,0,5,0,0,0,0⟩

private theorem row65_0 : suffix 8 pair65 0 = true := by decide +kernel

private theorem row65 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨2,1,0,5,0,0,0,0⟩ = true :=
  checked_eight (row65_0)

theorem batch8_21 :
    [⟨0,0,4,4,0,0,0,0⟩, ⟨3,0,0,5,0,0,0,0⟩, ⟨2,1,0,5,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row63, row64, row65, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
