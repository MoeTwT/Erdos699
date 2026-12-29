module

public import Erdos699.EightDoubleTable9
public import Erdos699.EightDoubleEngine
public import Erdos699.EightMoreOccupied

/-! # Degree nine, sections 11 through 20 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private theorem row10 : scanOne sixth9 seventh9 9 (occupied 9) ⟨2,5,2,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row11 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,7,2,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row12 : scanOne sixth9 seventh9 9 (occupied 9) ⟨6,0,3,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row13 : scanOne sixth9 seventh9 9 (occupied 9) ⟨4,2,3,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row14 : scanOne sixth9 seventh9 9 (occupied 9) ⟨3,3,3,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row15 : scanOne sixth9 seventh9 9 (occupied 9) ⟨2,4,3,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row16 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,6,3,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row17 : scanOne sixth9 seventh9 9 (occupied 9) ⟨5,0,4,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row18 : scanOne sixth9 seventh9 9 (occupied 9) ⟨3,2,4,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row19 : scanOne sixth9 seventh9 9 (occupied 9) ⟨2,3,4,0,0,0,0,0⟩ = true := by decide +kernel

theorem batchNine01 :
    [⟨2,5,2,0,0,0,0,0⟩,
     ⟨0,7,2,0,0,0,0,0⟩,
     ⟨6,0,3,0,0,0,0,0⟩,
     ⟨4,2,3,0,0,0,0,0⟩,
     ⟨3,3,3,0,0,0,0,0⟩,
     ⟨2,4,3,0,0,0,0,0⟩,
     ⟨0,6,3,0,0,0,0,0⟩,
     ⟨5,0,4,0,0,0,0,0⟩,
     ⟨3,2,4,0,0,0,0,0⟩,
     ⟨2,3,4,0,0,0,0,0⟩].all (scanOne sixth9 seventh9 9 (occupied 9)) = true := by
  simp only [List.all_cons, List.all_nil,
    row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
