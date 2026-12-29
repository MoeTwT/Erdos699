module

public import Erdos699.EightFiveScan

/-! # Checking the quintic sections for row three, group E -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.FiveScan

set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 50000

def batchE : List Roots :=
  [⟨2,2,2,2,3⟩, ⟨0,0,0,3,3⟩, ⟨0,0,1,3,3⟩, ⟨0,1,1,3,3⟩, ⟨1,1,1,3,3⟩, ⟨0,0,2,3,3⟩, ⟨0,1,2,3,3⟩, ⟨1,1,2,3,3⟩]

private theorem scan22223 : scan ⟨2,2,2,2,3⟩ = true := by decide +kernel
private theorem scan00033 : scan ⟨0,0,0,3,3⟩ = true := by decide +kernel
private theorem scan00133 : scan ⟨0,0,1,3,3⟩ = true := by decide +kernel
private theorem scan01133 : scan ⟨0,1,1,3,3⟩ = true := by decide +kernel
private theorem scan11133 : scan ⟨1,1,1,3,3⟩ = true := by decide +kernel
private theorem scan00233 : scan ⟨0,0,2,3,3⟩ = true := by decide +kernel
private theorem scan01233 : scan ⟨0,1,2,3,3⟩ = true := by decide +kernel
private theorem scan11233 : scan ⟨1,1,2,3,3⟩ = true := by decide +kernel

theorem verifiedE : batchE.all scan = true := by
  simp only [batchE, List.all_cons, List.all_nil,
    scan22223, scan00033, scan00133, scan01133, scan11133, scan00233, scan01233, scan11233, Bool.and_self]

end Erdos699.Peaks.Eight.Quint.FiveScan
