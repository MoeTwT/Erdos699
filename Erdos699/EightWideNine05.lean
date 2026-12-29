module

public import Erdos699.EightDoubleTable9
public import Erdos699.EightDoubleEngine
public import Erdos699.EightMoreOccupied

/-! # Degree nine, sections 51 through 60 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private theorem row50 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,6,0,3,0,0,0,0⟩ = true := by decide +kernel

private theorem row51 : scanOne sixth9 seventh9 9 (occupied 9) ⟨4,0,2,3,0,0,0,0⟩ = true := by decide +kernel

private theorem row52 : scanOne sixth9 seventh9 9 (occupied 9) ⟨2,2,2,3,0,0,0,0⟩ = true := by decide +kernel

private theorem row53 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,4,2,3,0,0,0,0⟩ = true := by decide +kernel

private theorem row54 : scanOne sixth9 seventh9 9 (occupied 9) ⟨3,0,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem row55 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,3,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem row56 : scanOne sixth9 seventh9 9 (occupied 9) ⟨2,0,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem row57 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,2,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem row58 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,0,6,3,0,0,0,0⟩ = true := by decide +kernel

private theorem row59 : scanOne sixth9 seventh9 9 (occupied 9) ⟨5,0,0,4,0,0,0,0⟩ = true := by decide +kernel

theorem batchNine05 :
    [⟨0,6,0,3,0,0,0,0⟩,
     ⟨4,0,2,3,0,0,0,0⟩,
     ⟨2,2,2,3,0,0,0,0⟩,
     ⟨0,4,2,3,0,0,0,0⟩,
     ⟨3,0,3,3,0,0,0,0⟩,
     ⟨0,3,3,3,0,0,0,0⟩,
     ⟨2,0,4,3,0,0,0,0⟩,
     ⟨0,2,4,3,0,0,0,0⟩,
     ⟨0,0,6,3,0,0,0,0⟩,
     ⟨5,0,0,4,0,0,0,0⟩].all (scanOne sixth9 seventh9 9 (occupied 9)) = true := by
  simp only [List.all_cons, List.all_nil,
    row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
