module

public import Erdos699.EightDoubleTable9
public import Erdos699.EightDoubleEngine
public import Erdos699.EightMoreOccupied

/-! # Degree nine, sections 61 through 70 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private theorem row60 : scanOne sixth9 seventh9 9 (occupied 9) ⟨3,2,0,4,0,0,0,0⟩ = true := by decide +kernel

private theorem row61 : scanOne sixth9 seventh9 9 (occupied 9) ⟨2,3,0,4,0,0,0,0⟩ = true := by decide +kernel

private theorem row62 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,5,0,4,0,0,0,0⟩ = true := by decide +kernel

private theorem row63 : scanOne sixth9 seventh9 9 (occupied 9) ⟨3,0,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem row64 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,3,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem row65 : scanOne sixth9 seventh9 9 (occupied 9) ⟨2,0,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem row66 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,2,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem row67 : scanOne sixth9 seventh9 9 (occupied 9) ⟨0,0,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem row68 : scanOne sixth9 seventh9 9 (occupied 9) ⟨4,0,0,5,0,0,0,0⟩ = true := by decide +kernel

private theorem row69 : scanOne sixth9 seventh9 9 (occupied 9) ⟨2,2,0,5,0,0,0,0⟩ = true := by decide +kernel

theorem batchNine06 :
    [⟨3,2,0,4,0,0,0,0⟩,
     ⟨2,3,0,4,0,0,0,0⟩,
     ⟨0,5,0,4,0,0,0,0⟩,
     ⟨3,0,2,4,0,0,0,0⟩,
     ⟨0,3,2,4,0,0,0,0⟩,
     ⟨2,0,3,4,0,0,0,0⟩,
     ⟨0,2,3,4,0,0,0,0⟩,
     ⟨0,0,5,4,0,0,0,0⟩,
     ⟨4,0,0,5,0,0,0,0⟩,
     ⟨2,2,0,5,0,0,0,0⟩].all (scanOne sixth9 seventh9 9 (occupied 9)) = true := by
  simp only [List.all_cons, List.all_nil,
    row60, row61, row62, row63, row64, row65, row66, row67, row68, row69, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
