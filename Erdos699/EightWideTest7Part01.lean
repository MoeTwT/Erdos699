module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 7, oriented free sections 4 through 6 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair3 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,6,0,1,0,0,0,0⟩

private theorem row3_0 : suffix 7 pair3 0 = true := by decide +kernel

private theorem row3 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,6,0,1,0,0,0,0⟩ = true :=
  checked_row (row3_0)

private def pair4 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,5,1,1,0,0,0,0⟩

private theorem row4_0 : band 7 pair4 0 223 = true := by decide +kernel
private theorem row4_223 : suffix 7 pair4 223 = true := by decide +kernel

private theorem row4 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,5,1,1,0,0,0,0⟩ = true :=
  checked_row (stitch row4_0 (row4_223))

private def pair5 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,4,2,1,0,0,0,0⟩

private theorem row5_0 : band 7 pair5 0 181 = true := by decide +kernel
private theorem row5_181 : band 7 pair5 181 46 = true := by decide +kernel
private theorem row5_227 : band 7 pair5 227 32 = true := by decide +kernel
private theorem row5_259 : suffix 7 pair5 259 = true := by decide +kernel

private theorem row5 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,4,2,1,0,0,0,0⟩ = true :=
  checked_row (stitch row5_0 (stitch row5_181 (stitch row5_227 (row5_259))))

theorem batch7_01 :
    [⟨0,6,0,1,0,0,0,0⟩, ⟨0,5,1,1,0,0,0,0⟩, ⟨0,4,2,1,0,0,0,0⟩].all
      (scanOne sixth7 seventh7 7 (rapidOccupied 7)) = true := by
  simp only [List.all_cons, List.all_nil, row3, row4, row5, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
