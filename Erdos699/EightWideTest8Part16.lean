module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 49 through 51 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair48 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,0,5,3,0,0,0,0⟩

private theorem row48_0 : suffix 8 pair48 0 = true := by decide +kernel

private theorem row48 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,0,5,3,0,0,0,0⟩ = true :=
  checked_eight (row48_0)

private def pair49 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨4,0,0,4,0,0,0,0⟩

private theorem row49_0 : band 8 pair49 0 302 = true := by decide +kernel
private theorem row49_302 : suffix 8 pair49 302 = true := by decide +kernel

private theorem row49 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨4,0,0,4,0,0,0,0⟩ = true :=
  checked_eight (stitch row49_0 (row49_302))

private def pair50 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨3,1,0,4,0,0,0,0⟩

private theorem row50_0 : band 8 pair50 0 303 = true := by decide +kernel
private theorem row50_303 : suffix 8 pair50 303 = true := by decide +kernel

private theorem row50 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨3,1,0,4,0,0,0,0⟩ = true :=
  checked_eight (stitch row50_0 (row50_303))

theorem batch8_16 :
    [⟨0,0,5,3,0,0,0,0⟩, ⟨4,0,0,4,0,0,0,0⟩, ⟨3,1,0,4,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row48, row49, row50, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
