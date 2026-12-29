module

public import Erdos699.EightDoubleTable9
public import Erdos699.EightDoubleEngine
public import Erdos699.EightMoreOccupied

/-! # Degree nine, sections 1 through 10 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private theorem row0 : scanOne sixth9 seventh9 9 (occupied 9) ⟨7,2,0,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row1 : scanOne sixth9 seventh9 9 (occupied 9) ⟨6,3,0,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row2 : scanOne sixth9 seventh9 9 (occupied 9) ⟨5,4,0,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row3 : scanOne sixth9 seventh9 9 (occupied 9) ⟨4,5,0,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row4 : scanOne sixth9 seventh9 9 (occupied 9) ⟨3,6,0,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row5 : scanOne sixth9 seventh9 9 (occupied 9) ⟨2,7,0,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row6 : scanOne sixth9 seventh9 9 (occupied 9) ⟨7,0,2,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row7 : scanOne sixth9 seventh9 9 (occupied 9) ⟨5,2,2,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row8 : scanOne sixth9 seventh9 9 (occupied 9) ⟨4,3,2,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row9 : scanOne sixth9 seventh9 9 (occupied 9) ⟨3,4,2,0,0,0,0,0⟩ = true := by decide +kernel

theorem batchNine00 :
    [⟨7,2,0,0,0,0,0,0⟩,
     ⟨6,3,0,0,0,0,0,0⟩,
     ⟨5,4,0,0,0,0,0,0⟩,
     ⟨4,5,0,0,0,0,0,0⟩,
     ⟨3,6,0,0,0,0,0,0⟩,
     ⟨2,7,0,0,0,0,0,0⟩,
     ⟨7,0,2,0,0,0,0,0⟩,
     ⟨5,2,2,0,0,0,0,0⟩,
     ⟨4,3,2,0,0,0,0,0⟩,
     ⟨3,4,2,0,0,0,0,0⟩].all (scanOne sixth9 seventh9 9 (occupied 9)) = true := by
  simp only [List.all_cons, List.all_nil,
    row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
