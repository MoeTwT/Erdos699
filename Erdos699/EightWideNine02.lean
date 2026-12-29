module

public import Erdos699.EightDoubleTable9
public import Erdos699.EightDoubleEngine
public import Erdos699.EightMoreOccupied

/-! # Degree nine, sections 21 through 30 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private theorem row20 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,5,4,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row21 : scanOne sixth9 seventh9 9 (occupied 9) ⟨4,0,5,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row22 : scanOne sixth9 seventh9 9 (occupied 9) ⟨2,2,5,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row23 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,4,5,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row24 : scanOne sixth9 seventh9 9 (occupied 9) ⟨3,0,6,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row25 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,3,6,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row26 : scanOne sixth9 seventh9 9 (occupied 9) ⟨2,0,7,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row27 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,2,7,0,0,0,0,0⟩ = true := by decide +kernel

private theorem row28 : scanOne sixth9 seventh9 9 (occupied 9) ⟨7,0,0,2,0,0,0,0⟩ = true := by decide +kernel

private theorem row29 : scanOne sixth9 seventh9 9 (occupied 9) ⟨5,2,0,2,0,0,0,0⟩ = true := by decide +kernel

theorem batchNine02 :
    [⟨0,5,4,0,0,0,0,0⟩,
     ⟨4,0,5,0,0,0,0,0⟩,
     ⟨2,2,5,0,0,0,0,0⟩,
     ⟨0,4,5,0,0,0,0,0⟩,
     ⟨3,0,6,0,0,0,0,0⟩,
     ⟨0,3,6,0,0,0,0,0⟩,
     ⟨2,0,7,0,0,0,0,0⟩,
     ⟨0,2,7,0,0,0,0,0⟩,
     ⟨7,0,0,2,0,0,0,0⟩,
     ⟨5,2,0,2,0,0,0,0⟩].all (scanOne sixth9 seventh9 9 (occupied 9)) = true := by
  simp only [List.all_cons, List.all_nil,
    row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
