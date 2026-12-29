module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 43 through 45 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair42 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,3,2,3,0,0,0,0⟩

private theorem row42_0 : band 8 pair42 0 334 = true := by decide +kernel
private theorem row42_334 : band 8 pair42 334 64 = true := by decide +kernel
private theorem row42_398 : suffix 8 pair42 398 = true := by decide +kernel

private theorem row42 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,3,2,3,0,0,0,0⟩ = true :=
  checked_eight (stitch row42_0 (stitch row42_334 (row42_398)))

private def pair43 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨2,0,3,3,0,0,0,0⟩

private theorem row43_0 : band 8 pair43 0 302 = true := by decide +kernel
private theorem row43_302 : band 8 pair43 302 44 = true := by decide +kernel
private theorem row43_346 : suffix 8 pair43 346 = true := by decide +kernel

private theorem row43 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨2,0,3,3,0,0,0,0⟩ = true :=
  checked_eight (stitch row43_0 (stitch row43_302 (row43_346)))

private def pair44 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,1,3,3,0,0,0,0⟩

private theorem row44_0 : suffix 8 pair44 0 = true := by decide +kernel

private theorem row44 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,1,3,3,0,0,0,0⟩ = true :=
  checked_eight (row44_0)

theorem batch8_14 :
    [⟨0,3,2,3,0,0,0,0⟩, ⟨2,0,3,3,0,0,0,0⟩, ⟨1,1,3,3,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row42, row43, row44, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
