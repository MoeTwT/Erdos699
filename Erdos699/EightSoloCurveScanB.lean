module

public import Erdos699.EightSoloCurveScan

/-! # Quartic row-three tests, group B -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo.Search

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

def batchB : List Roots :=
  [⟨0,1,2,2⟩,⟨1,1,2,2⟩,⟨0,2,2,2⟩,⟨1,2,2,2⟩,⟨0,0,0,3⟩,⟨0,0,1,3⟩,⟨0,1,1,3⟩,⟨1,1,1,3⟩]

private theorem scan0122 : scan ⟨0,1,2,2⟩ = true := by decide +kernel
private theorem scan1122 : scan ⟨1,1,2,2⟩ = true := by decide +kernel
private theorem scan0222 : scan ⟨0,2,2,2⟩ = true := by decide +kernel
private theorem scan1222 : scan ⟨1,2,2,2⟩ = true := by decide +kernel
private theorem scan0003 : scan ⟨0,0,0,3⟩ = true := by decide +kernel
private theorem scan0013 : scan ⟨0,0,1,3⟩ = true := by decide +kernel
private theorem scan0113 : scan ⟨0,1,1,3⟩ = true := by decide +kernel
private theorem scan1113 : scan ⟨1,1,1,3⟩ = true := by decide +kernel

theorem verifiedB : batchB.all scan = true := by
  simp only [batchB,List.all_cons,List.all_nil,
    scan0122,scan1122,scan0222,scan1222,scan0003,scan0013,scan0113,scan1113,Bool.and_self]

end Erdos699.Peaks.Eight.Solo.Search
