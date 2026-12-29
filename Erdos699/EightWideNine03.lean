module

public import Erdos699.EightDoubleTable9
public import Erdos699.EightDoubleEngine
public import Erdos699.EightMoreOccupied

/-! # Degree nine, sections 31 through 40 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private theorem row30 : scanOne sixth9 seventh9 9 (occupied 9) ⟨4,3,0,2,0,0,0,0⟩ = true := by decide +kernel

private theorem row31 : scanOne sixth9 seventh9 9 (occupied 9) ⟨3,4,0,2,0,0,0,0⟩ = true := by decide +kernel

private theorem row32 : scanOne sixth9 seventh9 9 (occupied 9) ⟨2,5,0,2,0,0,0,0⟩ = true := by decide +kernel

private theorem row33 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,7,0,2,0,0,0,0⟩ = true := by decide +kernel

private theorem row34 : scanOne sixth9 seventh9 9 (occupied 9) ⟨5,0,2,2,0,0,0,0⟩ = true := by decide +kernel

private theorem row35 : scanOne sixth9 seventh9 9 (occupied 9) ⟨3,2,2,2,0,0,0,0⟩ = true := by decide +kernel

private theorem row36 : scanOne sixth9 seventh9 9 (occupied 9) ⟨2,3,2,2,0,0,0,0⟩ = true := by decide +kernel

private theorem row37 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,5,2,2,0,0,0,0⟩ = true := by decide +kernel

private theorem row38 : scanOne sixth9 seventh9 9 (occupied 9) ⟨4,0,3,2,0,0,0,0⟩ = true := by decide +kernel

private theorem row39 : scanOne sixth9 seventh9 9 (occupied 9) ⟨2,2,3,2,0,0,0,0⟩ = true := by decide +kernel

theorem batchNine03 :
    [⟨4,3,0,2,0,0,0,0⟩,
     ⟨3,4,0,2,0,0,0,0⟩,
     ⟨2,5,0,2,0,0,0,0⟩,
     ⟨0,7,0,2,0,0,0,0⟩,
     ⟨5,0,2,2,0,0,0,0⟩,
     ⟨3,2,2,2,0,0,0,0⟩,
     ⟨2,3,2,2,0,0,0,0⟩,
     ⟨0,5,2,2,0,0,0,0⟩,
     ⟨4,0,3,2,0,0,0,0⟩,
     ⟨2,2,3,2,0,0,0,0⟩].all (scanOne sixth9 seventh9 9 (occupied 9)) = true := by
  simp only [List.all_cons, List.all_nil,
    row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
