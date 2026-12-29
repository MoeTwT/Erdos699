module

public import Erdos699.EightDoubleTable9
public import Erdos699.EightDoubleEngine
public import Erdos699.EightMoreOccupied

/-! # Degree nine, sections 41 through 50 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private theorem row40 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,4,3,2,0,0,0,0⟩ = true := by decide +kernel

private theorem row41 : scanOne sixth9 seventh9 9 (occupied 9) ⟨3,0,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem row42 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,3,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem row43 : scanOne sixth9 seventh9 9 (occupied 9) ⟨2,0,5,2,0,0,0,0⟩ = true := by decide +kernel

private theorem row44 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,2,5,2,0,0,0,0⟩ = true := by decide +kernel

private theorem row45 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,0,7,2,0,0,0,0⟩ = true := by decide +kernel

private theorem row46 : scanOne sixth9 seventh9 9 (occupied 9) ⟨6,0,0,3,0,0,0,0⟩ = true := by decide +kernel

private theorem row47 : scanOne sixth9 seventh9 9 (occupied 9) ⟨4,2,0,3,0,0,0,0⟩ = true := by decide +kernel

private theorem row48 : scanOne sixth9 seventh9 9 (occupied 9) ⟨3,3,0,3,0,0,0,0⟩ = true := by decide +kernel

private theorem row49 : scanOne sixth9 seventh9 9 (occupied 9) ⟨2,4,0,3,0,0,0,0⟩ = true := by decide +kernel

theorem batchNine04 :
    [⟨0,4,3,2,0,0,0,0⟩,
     ⟨3,0,4,2,0,0,0,0⟩,
     ⟨0,3,4,2,0,0,0,0⟩,
     ⟨2,0,5,2,0,0,0,0⟩,
     ⟨0,2,5,2,0,0,0,0⟩,
     ⟨0,0,7,2,0,0,0,0⟩,
     ⟨6,0,0,3,0,0,0,0⟩,
     ⟨4,2,0,3,0,0,0,0⟩,
     ⟨3,3,0,3,0,0,0,0⟩,
     ⟨2,4,0,3,0,0,0,0⟩].all (scanOne sixth9 seventh9 9 (occupied 9)) = true := by
  simp only [List.all_cons, List.all_nil,
    row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
