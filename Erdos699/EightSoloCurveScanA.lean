module

public import Erdos699.EightSoloCurveScan

/-! # Quartic row-three tests, group A -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo.Search

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

def batchA : List Roots :=
  [⟨0,0,0,1⟩,⟨0,0,1,1⟩,⟨0,1,1,1⟩,⟨0,0,0,2⟩,⟨0,0,1,2⟩,⟨0,1,1,2⟩,⟨1,1,1,2⟩,⟨0,0,2,2⟩]

private theorem scan0001 : scan ⟨0,0,0,1⟩ = true := by decide +kernel
private theorem scan0011 : scan ⟨0,0,1,1⟩ = true := by decide +kernel
private theorem scan0111 : scan ⟨0,1,1,1⟩ = true := by decide +kernel
private theorem scan0002 : scan ⟨0,0,0,2⟩ = true := by decide +kernel
private theorem scan0012 : scan ⟨0,0,1,2⟩ = true := by decide +kernel
private theorem scan0112 : scan ⟨0,1,1,2⟩ = true := by decide +kernel
private theorem scan1112 : scan ⟨1,1,1,2⟩ = true := by decide +kernel
private theorem scan0022 : scan ⟨0,0,2,2⟩ = true := by decide +kernel

theorem verifiedA : batchA.all scan = true := by
  simp only [batchA,List.all_cons,List.all_nil,
    scan0001,scan0011,scan0111,scan0002,scan0012,scan0112,scan1112,scan0022,Bool.and_self]

end Erdos699.Peaks.Eight.Solo.Search
