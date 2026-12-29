module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 7, oriented free sections 43 through 45 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair42 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,3,0,4,0,0,0,0⟩

private theorem row42_0 : suffix 7 pair42 0 = true := by decide +kernel

private theorem row42 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,3,0,4,0,0,0,0⟩ = true :=
  checked_row (row42_0)

private def pair43 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨2,0,1,4,0,0,0,0⟩

private theorem row43_0 : suffix 7 pair43 0 = true := by decide +kernel

private theorem row43 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨2,0,1,4,0,0,0,0⟩ = true :=
  checked_row (row43_0)

private def pair44 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨1,1,1,4,0,0,0,0⟩

private theorem row44_0 : suffix 7 pair44 0 = true := by decide +kernel

private theorem row44 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨1,1,1,4,0,0,0,0⟩ = true :=
  checked_row (row44_0)

theorem batch7_14 :
    [⟨0,3,0,4,0,0,0,0⟩, ⟨2,0,1,4,0,0,0,0⟩, ⟨1,1,1,4,0,0,0,0⟩].all
      (scanOne sixth7 seventh7 7 (rapidOccupied 7)) = true := by
  simp only [List.all_cons, List.all_nil, row42, row43, row44, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
