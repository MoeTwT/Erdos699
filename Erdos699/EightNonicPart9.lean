module

public import Erdos699.EightNonicScan
public import Erdos699.EightNonicTable6
public import Erdos699.EightNonicTable7

/-! # Nonic sections from 65 through 68 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Nonic
open Wide

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

private theorem pass64 : checkA six seven ⟨0,2,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem pass65 : checkA six seven ⟨2,2,0,5,0,0,0,0⟩ = true := by decide +kernel

private theorem pass66 : checkA six seven ⟨2,0,2,5,0,0,0,0⟩ = true := by decide +kernel

private theorem pass67 : checkA six seven ⟨0,2,2,5,0,0,0,0⟩ = true := by decide +kernel

theorem part9 : [⟨0,2,3,4,0,0,0,0⟩,⟨2,2,0,5,0,0,0,0⟩,⟨2,0,2,5,0,0,0,0⟩,⟨0,2,2,5,0,0,0,0⟩].all (checkA six seven) = true := by
  simp only [List.all_cons, List.all_nil, pass64, pass65, pass66, pass67, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Nonic
