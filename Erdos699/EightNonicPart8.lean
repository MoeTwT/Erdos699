module

public import Erdos699.EightNonicScan
public import Erdos699.EightNonicTable6
public import Erdos699.EightNonicTable7

/-! # Nonic sections from 49 through 64 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Nonic
open Wide

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

private theorem pass48 : checkA six seven ⟨1,3,2,3,0,0,0,0⟩ = true := by decide +kernel

private theorem pass49 : checkA six seven ⟨0,4,2,3,0,0,0,0⟩ = true := by decide +kernel

private theorem pass50 : checkA six seven ⟨3,0,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem pass51 : checkA six seven ⟨2,1,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem pass52 : checkA six seven ⟨1,2,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem pass53 : checkA six seven ⟨0,3,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem pass54 : checkA six seven ⟨2,0,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem pass55 : checkA six seven ⟨0,2,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem pass56 : checkA six seven ⟨3,2,0,4,0,0,0,0⟩ = true := by decide +kernel

private theorem pass57 : checkA six seven ⟨2,3,0,4,0,0,0,0⟩ = true := by decide +kernel

private theorem pass58 : checkA six seven ⟨2,2,1,4,0,0,0,0⟩ = true := by decide +kernel

private theorem pass59 : checkA six seven ⟨3,0,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem pass60 : checkA six seven ⟨2,1,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem pass61 : checkA six seven ⟨1,2,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem pass62 : checkA six seven ⟨0,3,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem pass63 : checkA six seven ⟨2,0,3,4,0,0,0,0⟩ = true := by decide +kernel

theorem part8 : [⟨1,3,2,3,0,0,0,0⟩,⟨0,4,2,3,0,0,0,0⟩,⟨3,0,3,3,0,0,0,0⟩,⟨2,1,3,3,0,0,0,0⟩,⟨1,2,3,3,0,0,0,0⟩,⟨0,3,3,3,0,0,0,0⟩,⟨2,0,4,3,0,0,0,0⟩,⟨0,2,4,3,0,0,0,0⟩,⟨3,2,0,4,0,0,0,0⟩,⟨2,3,0,4,0,0,0,0⟩,⟨2,2,1,4,0,0,0,0⟩,⟨3,0,2,4,0,0,0,0⟩,⟨2,1,2,4,0,0,0,0⟩,⟨1,2,2,4,0,0,0,0⟩,⟨0,3,2,4,0,0,0,0⟩,⟨2,0,3,4,0,0,0,0⟩].all (checkA six seven) = true := by
  simp only [List.all_cons, List.all_nil, pass48, pass49, pass50, pass51, pass52, pass53, pass54, pass55, pass56, pass57, pass58, pass59, pass60, pass61, pass62, pass63, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Nonic
