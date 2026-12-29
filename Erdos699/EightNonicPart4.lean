module

public import Erdos699.EightNonicScan
public import Erdos699.EightNonicTable6
public import Erdos699.EightNonicTable7

/-! # Nonic sections from 28 through 31 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Nonic
open Wide

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

private theorem pass27 : checkA six seven ⟨1,4,2,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass28 : checkA six seven ⟨0,5,2,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass29 : checkA six seven ⟨4,0,3,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass30 : checkA six seven ⟨3,1,3,2,0,0,0,0⟩ = true := by decide +kernel

theorem part4 : [⟨1,4,2,2,0,0,0,0⟩,⟨0,5,2,2,0,0,0,0⟩,⟨4,0,3,2,0,0,0,0⟩,⟨3,1,3,2,0,0,0,0⟩].all (checkA six seven) = true := by
  simp only [List.all_cons, List.all_nil, pass27, pass28, pass29, pass30, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Nonic
