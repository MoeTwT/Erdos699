module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 58 through 60 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair57 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,3,1,4,0,0,0,0⟩

private theorem row57_0 : suffix 8 pair57 0 = true := by decide +kernel

private theorem row57 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,3,1,4,0,0,0,0⟩ = true :=
  checked_eight (row57_0)

private def pair58 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨2,0,2,4,0,0,0,0⟩

private theorem row58_0 : band 8 pair58 0 308 = true := by decide +kernel
private theorem row58_308 : suffix 8 pair58 308 = true := by decide +kernel

private theorem row58 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨2,0,2,4,0,0,0,0⟩ = true :=
  checked_eight (stitch row58_0 (row58_308))

private def pair59 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,1,2,4,0,0,0,0⟩

private theorem row59_0 : suffix 8 pair59 0 = true := by decide +kernel

private theorem row59 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,1,2,4,0,0,0,0⟩ = true :=
  checked_eight (row59_0)

theorem batch8_19 :
    [⟨0,3,1,4,0,0,0,0⟩, ⟨2,0,2,4,0,0,0,0⟩, ⟨1,1,2,4,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row57, row58, row59, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
