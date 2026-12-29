module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 7, oriented free sections 58 through 58 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair57 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,0,1,6,0,0,0,0⟩

private theorem row57_0 : suffix 7 pair57 0 = true := by decide +kernel

private theorem row57 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,0,1,6,0,0,0,0⟩ = true :=
  checked_row (row57_0)

theorem batch7_19 :
    [⟨0,0,1,6,0,0,0,0⟩].all
      (scanOne sixth7 seventh7 7 (rapidOccupied 7)) = true := by
  simp only [List.all_cons, List.all_nil, row57, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
