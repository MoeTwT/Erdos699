module

public import Erdos699.EightDoubleTable9
public import Erdos699.EightDoubleEngine
public import Erdos699.EightMoreOccupied

/-! # Degree nine, sections 71 through 80 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private theorem row70 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,4,0,5,0,0,0,0⟩ = true := by decide +kernel

private theorem row71 : scanOne sixth9 seventh9 9 (occupied 9) ⟨2,0,2,5,0,0,0,0⟩ = true := by decide +kernel

private theorem row72 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,2,2,5,0,0,0,0⟩ = true := by decide +kernel

private theorem row73 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,0,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem row74 : scanOne sixth9 seventh9 9 (occupied 9) ⟨3,0,0,6,0,0,0,0⟩ = true := by decide +kernel

private theorem row75 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,3,0,6,0,0,0,0⟩ = true := by decide +kernel

private theorem row76 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,0,3,6,0,0,0,0⟩ = true := by decide +kernel

private theorem row77 : scanOne sixth9 seventh9 9 (occupied 9) ⟨2,0,0,7,0,0,0,0⟩ = true := by decide +kernel

private theorem row78 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,2,0,7,0,0,0,0⟩ = true := by decide +kernel

private theorem row79 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,0,2,7,0,0,0,0⟩ = true := by decide +kernel

theorem batchNine07 :
    [⟨0,4,0,5,0,0,0,0⟩,
     ⟨2,0,2,5,0,0,0,0⟩,
     ⟨0,2,2,5,0,0,0,0⟩,
     ⟨0,0,4,5,0,0,0,0⟩,
     ⟨3,0,0,6,0,0,0,0⟩,
     ⟨0,3,0,6,0,0,0,0⟩,
     ⟨0,0,3,6,0,0,0,0⟩,
     ⟨2,0,0,7,0,0,0,0⟩,
     ⟨0,2,0,7,0,0,0,0⟩,
     ⟨0,0,2,7,0,0,0,0⟩].all (scanOne sixth9 seventh9 9 (occupied 9)) = true := by
  simp only [List.all_cons, List.all_nil,
    row70, row71, row72, row73, row74, row75, row76, row77, row78, row79, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
