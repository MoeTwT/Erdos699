module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 31 through 33 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair30 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,1,5,2,0,0,0,0⟩

private theorem row30_0 : suffix 8 pair30 0 = true := by decide +kernel

private theorem row30 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,1,5,2,0,0,0,0⟩ = true :=
  checked_eight (row30_0)

private def pair31 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,0,6,2,0,0,0,0⟩

private theorem row31_0 : suffix 8 pair31 0 = true := by decide +kernel

private theorem row31 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,0,6,2,0,0,0,0⟩ = true :=
  checked_eight (row31_0)

private def pair32 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨2,3,0,3,0,0,0,0⟩

private theorem row32_0 : band 8 pair32 0 184 = true := by decide +kernel
private theorem row32_184 : band 8 pair32 184 114 = true := by decide +kernel
private theorem row32_298 : band 8 pair32 298 37 = true := by decide +kernel
private theorem row32_335 : suffix 8 pair32 335 = true := by decide +kernel

private theorem row32 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨2,3,0,3,0,0,0,0⟩ = true :=
  checked_eight (stitch row32_0 (stitch row32_184 (stitch row32_298 (row32_335))))

theorem batch8_10 :
    [⟨0,1,5,2,0,0,0,0⟩, ⟨0,0,6,2,0,0,0,0⟩, ⟨2,3,0,3,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row30, row31, row32, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
