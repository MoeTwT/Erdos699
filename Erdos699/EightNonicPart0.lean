module

public import Erdos699.EightNonicScan
public import Erdos699.EightNonicTable6
public import Erdos699.EightNonicTable7

/-! # Nonic sections from 1 through 16 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Nonic
open Wide

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

private theorem pass0 : checkA six seven ⟨5,2,2,0,0,0,0,0⟩ = true := by decide +kernel

private theorem pass1 : checkA six seven ⟨4,3,2,0,0,0,0,0⟩ = true := by decide +kernel

private theorem pass2 : checkA six seven ⟨3,4,2,0,0,0,0,0⟩ = true := by decide +kernel

private theorem pass3 : checkA six seven ⟨2,5,2,0,0,0,0,0⟩ = true := by decide +kernel

private theorem pass4 : checkA six seven ⟨4,2,3,0,0,0,0,0⟩ = true := by decide +kernel

private theorem pass5 : checkA six seven ⟨3,3,3,0,0,0,0,0⟩ = true := by decide +kernel

private theorem pass6 : checkA six seven ⟨2,4,3,0,0,0,0,0⟩ = true := by decide +kernel

private theorem pass7 : checkA six seven ⟨3,2,4,0,0,0,0,0⟩ = true := by decide +kernel

private theorem pass8 : checkA six seven ⟨2,3,4,0,0,0,0,0⟩ = true := by decide +kernel

private theorem pass9 : checkA six seven ⟨2,2,5,0,0,0,0,0⟩ = true := by decide +kernel

private theorem pass10 : checkA six seven ⟨4,2,2,1,0,0,0,0⟩ = true := by decide +kernel

private theorem pass11 : checkA six seven ⟨3,3,2,1,0,0,0,0⟩ = true := by decide +kernel

private theorem pass12 : checkA six seven ⟨2,4,2,1,0,0,0,0⟩ = true := by decide +kernel

private theorem pass13 : checkA six seven ⟨3,2,3,1,0,0,0,0⟩ = true := by decide +kernel

private theorem pass14 : checkA six seven ⟨2,3,3,1,0,0,0,0⟩ = true := by decide +kernel

private theorem pass15 : checkA six seven ⟨2,2,4,1,0,0,0,0⟩ = true := by decide +kernel

theorem part0 : [⟨5,2,2,0,0,0,0,0⟩,⟨4,3,2,0,0,0,0,0⟩,⟨3,4,2,0,0,0,0,0⟩,⟨2,5,2,0,0,0,0,0⟩,⟨4,2,3,0,0,0,0,0⟩,⟨3,3,3,0,0,0,0,0⟩,⟨2,4,3,0,0,0,0,0⟩,⟨3,2,4,0,0,0,0,0⟩,⟨2,3,4,0,0,0,0,0⟩,⟨2,2,5,0,0,0,0,0⟩,⟨4,2,2,1,0,0,0,0⟩,⟨3,3,2,1,0,0,0,0⟩,⟨2,4,2,1,0,0,0,0⟩,⟨3,2,3,1,0,0,0,0⟩,⟨2,3,3,1,0,0,0,0⟩,⟨2,2,4,1,0,0,0,0⟩].all (checkA six seven) = true := by
  simp only [List.all_cons, List.all_nil, pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8, pass9, pass10, pass11, pass12, pass13, pass14, pass15, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Nonic
