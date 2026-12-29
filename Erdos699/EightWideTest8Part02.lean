module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 7 through 9 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair6 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,5,2,1,0,0,0,0⟩

private theorem row6_0 : band 8 pair6 0 335 = true := by decide +kernel
private theorem row6_335 : suffix 8 pair6 335 = true := by decide +kernel

private theorem row6 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,5,2,1,0,0,0,0⟩ = true :=
  checked_eight (stitch row6_0 (row6_335))

private def pair7 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,3,3,1,0,0,0,0⟩

private theorem row7_0 : band 8 pair7 0 369 = true := by decide +kernel
private theorem row7_369 : suffix 8 pair7 369 = true := by decide +kernel

private theorem row7 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,3,3,1,0,0,0,0⟩ = true :=
  checked_eight (stitch row7_0 (row7_369))

private def pair8 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,4,3,1,0,0,0,0⟩

private theorem row8_0 : band 8 pair8 0 335 = true := by decide +kernel
private theorem row8_335 : band 8 pair8 335 53 = true := by decide +kernel
private theorem row8_388 : suffix 8 pair8 388 = true := by decide +kernel

private theorem row8 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,4,3,1,0,0,0,0⟩ = true :=
  checked_eight (stitch row8_0 (stitch row8_335 (row8_388)))

theorem batch8_02 :
    [⟨0,5,2,1,0,0,0,0⟩, ⟨1,3,3,1,0,0,0,0⟩, ⟨0,4,3,1,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row6, row7, row8, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
