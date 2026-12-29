module

public import Erdos699.EightFiveScan

/-! # Checking the quintic sections for row three, group D -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.FiveScan

set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 50000

def batchD : List Roots :=
  [⟨0,0,1,2,3⟩, ⟨0,1,1,2,3⟩, ⟨1,1,1,2,3⟩, ⟨0,0,2,2,3⟩, ⟨0,1,2,2,3⟩, ⟨1,1,2,2,3⟩, ⟨0,2,2,2,3⟩, ⟨1,2,2,2,3⟩]

private theorem scan00123 : scan ⟨0,0,1,2,3⟩ = true := by decide +kernel
private theorem scan01123 : scan ⟨0,1,1,2,3⟩ = true := by decide +kernel
private theorem scan11123 : scan ⟨1,1,1,2,3⟩ = true := by decide +kernel
private theorem scan00223 : scan ⟨0,0,2,2,3⟩ = true := by decide +kernel
private theorem scan01223 : scan ⟨0,1,2,2,3⟩ = true := by decide +kernel
private theorem scan11223 : scan ⟨1,1,2,2,3⟩ = true := by decide +kernel
private theorem scan02223 : scan ⟨0,2,2,2,3⟩ = true := by decide +kernel
private theorem scan12223 : scan ⟨1,2,2,2,3⟩ = true := by decide +kernel

theorem verifiedD : batchD.all scan = true := by
  simp only [batchD, List.all_cons, List.all_nil,
    scan00123, scan01123, scan11123, scan00223, scan01223, scan11223, scan02223, scan12223, Bool.and_self]

end Erdos699.Peaks.Eight.Quint.FiveScan
