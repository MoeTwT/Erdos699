module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 61 through 63 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair60 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,2,2,4,0,0,0,0⟩

private theorem row60_0 : band 8 pair60 0 349 = true := by decide +kernel
private theorem row60_349 : suffix 8 pair60 349 = true := by decide +kernel

private theorem row60 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,2,2,4,0,0,0,0⟩ = true :=
  checked_eight (stitch row60_0 (row60_349))

private def pair61 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,0,3,4,0,0,0,0⟩

private theorem row61_0 : suffix 8 pair61 0 = true := by decide +kernel

private theorem row61 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,0,3,4,0,0,0,0⟩ = true :=
  checked_eight (row61_0)

private def pair62 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,1,3,4,0,0,0,0⟩

private theorem row62_0 : suffix 8 pair62 0 = true := by decide +kernel

private theorem row62 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,1,3,4,0,0,0,0⟩ = true :=
  checked_eight (row62_0)

theorem batch8_20 :
    [⟨0,2,2,4,0,0,0,0⟩, ⟨1,0,3,4,0,0,0,0⟩, ⟨0,1,3,4,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row60, row61, row62, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
