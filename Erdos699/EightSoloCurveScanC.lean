module

public import Erdos699.EightSoloCurveScan

/-! # Quartic row-three tests, group C -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo.Search

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

def batchC : List Roots :=
  [⟨0,0,2,3⟩,⟨0,1,2,3⟩,⟨1,1,2,3⟩,⟨0,2,2,3⟩,⟨1,2,2,3⟩,⟨2,2,2,3⟩,⟨0,0,3,3⟩,⟨0,1,3,3⟩]

private theorem scan0023 : scan ⟨0,0,2,3⟩ = true := by decide +kernel
private theorem scan0123 : scan ⟨0,1,2,3⟩ = true := by decide +kernel
private theorem scan1123 : scan ⟨1,1,2,3⟩ = true := by decide +kernel
private theorem scan0223 : scan ⟨0,2,2,3⟩ = true := by decide +kernel
private theorem scan1223 : scan ⟨1,2,2,3⟩ = true := by decide +kernel
private theorem scan2223 : scan ⟨2,2,2,3⟩ = true := by decide +kernel
private theorem scan0033 : scan ⟨0,0,3,3⟩ = true := by decide +kernel
private theorem scan0133 : scan ⟨0,1,3,3⟩ = true := by decide +kernel

theorem verifiedC : batchC.all scan = true := by
  simp only [batchC,List.all_cons,List.all_nil,
    scan0023,scan0123,scan1123,scan0223,scan1223,scan2223,scan0033,scan0133,Bool.and_self]

end Erdos699.Peaks.Eight.Solo.Search
