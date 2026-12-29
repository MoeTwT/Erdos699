module

public import Erdos699.EightSoloCurveScan

/-! # Quartic row-three tests, group D -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo.Search

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

def batchD : List Roots :=
  [⟨1,1,3,3⟩,⟨0,2,3,3⟩,⟨1,2,3,3⟩,⟨2,2,3,3⟩,⟨0,3,3,3⟩,⟨1,3,3,3⟩,⟨2,3,3,3⟩]

private theorem scan1133 : scan ⟨1,1,3,3⟩ = true := by decide +kernel
private theorem scan0233 : scan ⟨0,2,3,3⟩ = true := by decide +kernel
private theorem scan1233 : scan ⟨1,2,3,3⟩ = true := by decide +kernel
private theorem scan2233 : scan ⟨2,2,3,3⟩ = true := by decide +kernel
private theorem scan0333 : scan ⟨0,3,3,3⟩ = true := by decide +kernel
private theorem scan1333 : scan ⟨1,3,3,3⟩ = true := by decide +kernel
private theorem scan2333 : scan ⟨2,3,3,3⟩ = true := by decide +kernel

theorem verifiedD : batchD.all scan = true := by
  simp only [batchD,List.all_cons,List.all_nil,
    scan1133,scan0233,scan1233,scan2233,scan0333,scan1333,scan2333,Bool.and_self]

end Erdos699.Peaks.Eight.Solo.Search
