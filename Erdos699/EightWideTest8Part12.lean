module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 37 through 39 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair36 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨2,2,1,3,0,0,0,0⟩

private theorem row36_0 : band 8 pair36 0 250 = true := by decide +kernel
private theorem row36_250 : band 8 pair36 250 82 = true := by decide +kernel
private theorem row36_332 : suffix 8 pair36 332 = true := by decide +kernel

private theorem row36 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨2,2,1,3,0,0,0,0⟩ = true :=
  checked_eight (stitch row36_0 (stitch row36_250 (row36_332)))

private def pair37 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,3,1,3,0,0,0,0⟩

private theorem row37_0 : suffix 8 pair37 0 = true := by decide +kernel

private theorem row37 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,3,1,3,0,0,0,0⟩ = true :=
  checked_eight (row37_0)

private def pair38 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,4,1,3,0,0,0,0⟩

private theorem row38_0 : band 8 pair38 0 372 = true := by decide +kernel
private theorem row38_372 : suffix 8 pair38 372 = true := by decide +kernel

private theorem row38 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,4,1,3,0,0,0,0⟩ = true :=
  checked_eight (stitch row38_0 (row38_372))

theorem batch8_12 :
    [⟨2,2,1,3,0,0,0,0⟩, ⟨1,3,1,3,0,0,0,0⟩, ⟨0,4,1,3,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row36, row37, row38, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
