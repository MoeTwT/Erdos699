module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 16 through 18 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair15 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,0,7,1,0,0,0,0⟩

private theorem row15_0 : suffix 8 pair15 0 = true := by decide +kernel

private theorem row15 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,0,7,1,0,0,0,0⟩ = true :=
  checked_eight (row15_0)

private def pair16 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,5,0,2,0,0,0,0⟩

private theorem row16_0 : band 8 pair16 0 332 = true := by decide +kernel
private theorem row16_332 : suffix 8 pair16 332 = true := by decide +kernel

private theorem row16 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,5,0,2,0,0,0,0⟩ = true :=
  checked_eight (stitch row16_0 (row16_332))

private def pair17 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,6,0,2,0,0,0,0⟩

private theorem row17_0 : suffix 8 pair17 0 = true := by decide +kernel

private theorem row17 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,6,0,2,0,0,0,0⟩ = true :=
  checked_eight (row17_0)

theorem batch8_05 :
    [⟨0,0,7,1,0,0,0,0⟩, ⟨1,5,0,2,0,0,0,0⟩, ⟨0,6,0,2,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row15, row16, row17, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
