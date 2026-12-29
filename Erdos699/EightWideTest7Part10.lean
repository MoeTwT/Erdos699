module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 7, oriented free sections 31 through 33 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair30 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨2,1,1,3,0,0,0,0⟩

private theorem row30_0 : band 7 pair30 0 168 = true := by decide +kernel
private theorem row30_168 : band 7 pair30 168 46 = true := by decide +kernel
private theorem row30_214 : suffix 7 pair30 214 = true := by decide +kernel

private theorem row30 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨2,1,1,3,0,0,0,0⟩ = true :=
  checked_row (stitch row30_0 (stitch row30_168 (row30_214)))

private def pair31 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨1,2,1,3,0,0,0,0⟩

private theorem row31_0 : band 7 pair31 0 177 = true := by decide +kernel
private theorem row31_177 : band 7 pair31 177 53 = true := by decide +kernel
private theorem row31_230 : suffix 7 pair31 230 = true := by decide +kernel

private theorem row31 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨1,2,1,3,0,0,0,0⟩ = true :=
  checked_row (stitch row31_0 (stitch row31_177 (row31_230)))

private def pair32 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,3,1,3,0,0,0,0⟩

private theorem row32_0 : band 7 pair32 0 231 = true := by decide +kernel
private theorem row32_231 : suffix 7 pair32 231 = true := by decide +kernel

private theorem row32 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,3,1,3,0,0,0,0⟩ = true :=
  checked_row (stitch row32_0 (row32_231))

theorem batch7_10 :
    [⟨2,1,1,3,0,0,0,0⟩, ⟨1,2,1,3,0,0,0,0⟩, ⟨0,3,1,3,0,0,0,0⟩].all
      (scanOne sixth7 seventh7 7 (rapidOccupied 7)) = true := by
  simp only [List.all_cons, List.all_nil, row30, row31, row32, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
