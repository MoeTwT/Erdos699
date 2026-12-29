module

public import Erdos699.EightNonicScan
public import Erdos699.EightNonicTable6
public import Erdos699.EightNonicTable7

/-! # Nonic sections from 32 through 32 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Nonic
open Wide

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

private theorem pass31 : checkA six seven ⟨2,2,3,2,0,0,0,0⟩ = true := by decide +kernel

theorem part5 : [⟨2,2,3,2,0,0,0,0⟩].all (checkA six seven) = true := by
  simp only [List.all_cons, List.all_nil, pass31, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Nonic
