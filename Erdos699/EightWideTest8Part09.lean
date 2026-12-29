module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 28 through 30 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair27 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,1,4,2,0,0,0,0⟩

private theorem row27_0 : suffix 8 pair27 0 = true := by decide +kernel

private theorem row27 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,1,4,2,0,0,0,0⟩ = true :=
  checked_eight (row27_0)

private def pair28 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,2,4,2,0,0,0,0⟩

private theorem row28_0 : band 8 pair28 0 334 = true := by decide +kernel
private theorem row28_334 : band 8 pair28 334 46 = true := by decide +kernel
private theorem row28_380 : suffix 8 pair28 380 = true := by decide +kernel

private theorem row28 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,2,4,2,0,0,0,0⟩ = true :=
  checked_eight (stitch row28_0 (stitch row28_334 (row28_380)))

private def pair29 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,0,5,2,0,0,0,0⟩

private theorem row29_0 : band 8 pair29 0 432 = true := by decide +kernel
private theorem row29_432 : suffix 8 pair29 432 = true := by decide +kernel

private theorem row29 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,0,5,2,0,0,0,0⟩ = true :=
  checked_eight (stitch row29_0 (row29_432))

theorem batch8_09 :
    [⟨1,1,4,2,0,0,0,0⟩, ⟨0,2,4,2,0,0,0,0⟩, ⟨1,0,5,2,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row27, row28, row29, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
