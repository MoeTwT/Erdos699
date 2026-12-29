module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 34 through 36 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair33 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,4,0,3,0,0,0,0⟩

private theorem row33_0 : band 8 pair33 0 334 = true := by decide +kernel
private theorem row33_334 : suffix 8 pair33 334 = true := by decide +kernel

private theorem row33 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,4,0,3,0,0,0,0⟩ = true :=
  checked_eight (stitch row33_0 (row33_334))

private def pair34 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,5,0,3,0,0,0,0⟩

private theorem row34_0 : band 8 pair34 0 401 = true := by decide +kernel
private theorem row34_401 : suffix 8 pair34 401 = true := by decide +kernel

private theorem row34 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,5,0,3,0,0,0,0⟩ = true :=
  checked_eight (stitch row34_0 (row34_401))

private def pair35 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨3,1,1,3,0,0,0,0⟩

private theorem row35_0 : suffix 8 pair35 0 = true := by decide +kernel

private theorem row35 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨3,1,1,3,0,0,0,0⟩ = true :=
  checked_eight (row35_0)

theorem batch8_11 :
    [⟨1,4,0,3,0,0,0,0⟩, ⟨0,5,0,3,0,0,0,0⟩, ⟨3,1,1,3,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row33, row34, row35, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
