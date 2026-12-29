module

public import Erdos699.EightNonicScan
public import Erdos699.EightNonicTable6
public import Erdos699.EightNonicTable7

/-! # Nonic sections from 17 through 25 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Nonic
open Wide

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

private theorem pass16 : checkA six seven ⟨5,2,0,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass17 : checkA six seven ⟨4,3,0,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass18 : checkA six seven ⟨3,4,0,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass19 : checkA six seven ⟨2,5,0,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass20 : checkA six seven ⟨4,2,1,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass21 : checkA six seven ⟨3,3,1,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass22 : checkA six seven ⟨2,4,1,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass23 : checkA six seven ⟨5,0,2,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass24 : checkA six seven ⟨4,1,2,2,0,0,0,0⟩ = true := by decide +kernel

theorem part1 : [⟨5,2,0,2,0,0,0,0⟩,⟨4,3,0,2,0,0,0,0⟩,⟨3,4,0,2,0,0,0,0⟩,⟨2,5,0,2,0,0,0,0⟩,⟨4,2,1,2,0,0,0,0⟩,⟨3,3,1,2,0,0,0,0⟩,⟨2,4,1,2,0,0,0,0⟩,⟨5,0,2,2,0,0,0,0⟩,⟨4,1,2,2,0,0,0,0⟩].all (checkA six seven) = true := by
  simp only [List.all_cons, List.all_nil, pass16, pass17, pass18, pass19, pass20, pass21, pass22, pass23, pass24, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Nonic
