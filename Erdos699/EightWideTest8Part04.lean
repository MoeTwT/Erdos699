module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 13 through 15 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair12 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,2,5,1,0,0,0,0⟩

private theorem row12_0 : band 8 pair12 0 434 = true := by decide +kernel
private theorem row12_434 : suffix 8 pair12 434 = true := by decide +kernel

private theorem row12 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,2,5,1,0,0,0,0⟩ = true :=
  checked_eight (stitch row12_0 (row12_434))

private def pair13 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,0,6,1,0,0,0,0⟩

private theorem row13_0 : suffix 8 pair13 0 = true := by decide +kernel

private theorem row13 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,0,6,1,0,0,0,0⟩ = true :=
  checked_eight (row13_0)

private def pair14 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,1,6,1,0,0,0,0⟩

private theorem row14_0 : suffix 8 pair14 0 = true := by decide +kernel

private theorem row14 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,1,6,1,0,0,0,0⟩ = true :=
  checked_eight (row14_0)

theorem batch8_04 :
    [⟨0,2,5,1,0,0,0,0⟩, ⟨1,0,6,1,0,0,0,0⟩, ⟨0,1,6,1,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row12, row13, row14, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
