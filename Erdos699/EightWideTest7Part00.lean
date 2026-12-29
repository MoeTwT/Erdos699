module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 7, oriented free sections 1 through 3 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair0 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,3,4,0,0,0,0,0⟩

private theorem row0_0 : band 7 pair0 0 227 = true := by decide +kernel
private theorem row0_227 : band 7 pair0 227 32 = true := by decide +kernel
private theorem row0_259 : suffix 7 pair0 259 = true := by decide +kernel

private theorem row0 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,3,4,0,0,0,0,0⟩ = true :=
  checked_row (stitch row0_0 (stitch row0_227 (row0_259)))

private def pair1 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,2,5,0,0,0,0,0⟩

private theorem row1_0 : suffix 7 pair1 0 = true := by decide +kernel

private theorem row1 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,2,5,0,0,0,0,0⟩ = true :=
  checked_row (row1_0)

private def pair2 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,1,6,0,0,0,0,0⟩

private theorem row2_0 : suffix 7 pair2 0 = true := by decide +kernel

private theorem row2 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,1,6,0,0,0,0,0⟩ = true :=
  checked_row (row2_0)

theorem batch7_00 :
    [⟨0,3,4,0,0,0,0,0⟩, ⟨0,2,5,0,0,0,0,0⟩, ⟨0,1,6,0,0,0,0,0⟩].all
      (scanOne sixth7 seventh7 7 (rapidOccupied 7)) = true := by
  simp only [List.all_cons, List.all_nil, row0, row1, row2, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
