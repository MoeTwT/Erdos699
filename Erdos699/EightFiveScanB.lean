module

public import Erdos699.EightFiveScan

/-! # Checking the quintic sections for row three, group B -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.FiveScan

set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 50000

def batchB : List Roots :=
  [⟨1,1,1,1,2⟩, ⟨0,0,0,2,2⟩, ⟨0,0,1,2,2⟩, ⟨0,1,1,2,2⟩, ⟨1,1,1,2,2⟩, ⟨0,0,2,2,2⟩, ⟨0,1,2,2,2⟩, ⟨1,1,2,2,2⟩]

private theorem scan11112 : scan ⟨1,1,1,1,2⟩ = true := by decide +kernel
private theorem scan00022 : scan ⟨0,0,0,2,2⟩ = true := by decide +kernel
private theorem scan00122 : scan ⟨0,0,1,2,2⟩ = true := by decide +kernel
private theorem scan01122 : scan ⟨0,1,1,2,2⟩ = true := by decide +kernel
private theorem scan11122 : scan ⟨1,1,1,2,2⟩ = true := by decide +kernel
private theorem scan00222 : scan ⟨0,0,2,2,2⟩ = true := by decide +kernel
private theorem scan01222 : scan ⟨0,1,2,2,2⟩ = true := by decide +kernel
private theorem scan11222 : scan ⟨1,1,2,2,2⟩ = true := by decide +kernel

theorem verifiedB : batchB.all scan = true := by
  simp only [batchB, List.all_cons, List.all_nil,
    scan11112, scan00022, scan00122, scan01122, scan11122, scan00222, scan01222, scan11222, Bool.and_self]

end Erdos699.Peaks.Eight.Quint.FiveScan
