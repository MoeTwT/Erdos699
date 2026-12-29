module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 10 through 12 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair9 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,2,4,1,0,0,0,0⟩

private theorem row9_0 : suffix 8 pair9 0 = true := by decide +kernel

private theorem row9 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,2,4,1,0,0,0,0⟩ = true :=
  checked_eight (row9_0)

private def pair10 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,3,4,1,0,0,0,0⟩

private theorem row10_0 : band 8 pair10 0 370 = true := by decide +kernel
private theorem row10_370 : band 8 pair10 370 18 = true := by decide +kernel
private theorem row10_388 : suffix 8 pair10 388 = true := by decide +kernel

private theorem row10 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,3,4,1,0,0,0,0⟩ = true :=
  checked_eight (stitch row10_0 (stitch row10_370 (row10_388)))

private def pair11 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,1,5,1,0,0,0,0⟩

private theorem row11_0 : suffix 8 pair11 0 = true := by decide +kernel

private theorem row11 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,1,5,1,0,0,0,0⟩ = true :=
  checked_eight (row11_0)

theorem batch8_03 :
    [⟨1,2,4,1,0,0,0,0⟩, ⟨0,3,4,1,0,0,0,0⟩, ⟨1,1,5,1,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row9, row10, row11, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
