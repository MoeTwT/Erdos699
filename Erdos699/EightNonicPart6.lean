module

public import Erdos699.EightNonicScan
public import Erdos699.EightNonicTable6
public import Erdos699.EightNonicTable7

/-! # Nonic sections from 33 through 47 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Nonic
open Wide

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

private theorem pass32 : checkA six seven ⟨1,3,3,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass33 : checkA six seven ⟨0,4,3,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass34 : checkA six seven ⟨3,0,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass35 : checkA six seven ⟨2,1,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass36 : checkA six seven ⟨1,2,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass37 : checkA six seven ⟨0,3,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass38 : checkA six seven ⟨2,0,5,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass39 : checkA six seven ⟨0,2,5,2,0,0,0,0⟩ = true := by decide +kernel

private theorem pass40 : checkA six seven ⟨4,2,0,3,0,0,0,0⟩ = true := by decide +kernel

private theorem pass41 : checkA six seven ⟨3,3,0,3,0,0,0,0⟩ = true := by decide +kernel

private theorem pass42 : checkA six seven ⟨2,4,0,3,0,0,0,0⟩ = true := by decide +kernel

private theorem pass43 : checkA six seven ⟨3,2,1,3,0,0,0,0⟩ = true := by decide +kernel

private theorem pass44 : checkA six seven ⟨2,3,1,3,0,0,0,0⟩ = true := by decide +kernel

private theorem pass45 : checkA six seven ⟨4,0,2,3,0,0,0,0⟩ = true := by decide +kernel

private theorem pass46 : checkA six seven ⟨3,1,2,3,0,0,0,0⟩ = true := by decide +kernel

theorem part6 : [⟨1,3,3,2,0,0,0,0⟩,⟨0,4,3,2,0,0,0,0⟩,⟨3,0,4,2,0,0,0,0⟩,⟨2,1,4,2,0,0,0,0⟩,⟨1,2,4,2,0,0,0,0⟩,⟨0,3,4,2,0,0,0,0⟩,⟨2,0,5,2,0,0,0,0⟩,⟨0,2,5,2,0,0,0,0⟩,⟨4,2,0,3,0,0,0,0⟩,⟨3,3,0,3,0,0,0,0⟩,⟨2,4,0,3,0,0,0,0⟩,⟨3,2,1,3,0,0,0,0⟩,⟨2,3,1,3,0,0,0,0⟩,⟨4,0,2,3,0,0,0,0⟩,⟨3,1,2,3,0,0,0,0⟩].all (checkA six seven) = true := by
  simp only [List.all_cons, List.all_nil, pass32, pass33, pass34, pass35, pass36, pass37, pass38, pass39, pass40, pass41, pass42, pass43, pass44, pass45, pass46, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Nonic
