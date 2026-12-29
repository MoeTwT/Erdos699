module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 46 through 48 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair45 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,2,3,3,0,0,0,0⟩

private theorem row45_0 : band 8 pair45 0 341 = true := by decide +kernel
private theorem row45_341 : suffix 8 pair45 341 = true := by decide +kernel

private theorem row45 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,2,3,3,0,0,0,0⟩ = true :=
  checked_eight (stitch row45_0 (row45_341))

private def pair46 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,0,4,3,0,0,0,0⟩

private theorem row46_0 : suffix 8 pair46 0 = true := by decide +kernel

private theorem row46 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,0,4,3,0,0,0,0⟩ = true :=
  checked_eight (row46_0)

private def pair47 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,1,4,3,0,0,0,0⟩

private theorem row47_0 : suffix 8 pair47 0 = true := by decide +kernel

private theorem row47 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,1,4,3,0,0,0,0⟩ = true :=
  checked_eight (row47_0)

theorem batch8_15 :
    [⟨0,2,3,3,0,0,0,0⟩, ⟨1,0,4,3,0,0,0,0⟩, ⟨0,1,4,3,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row45, row46, row47, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
