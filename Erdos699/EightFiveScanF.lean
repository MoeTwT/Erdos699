module

public import Erdos699.EightFiveScan

/-! # Checking the quintic sections for row three, group F -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.FiveScan

set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 50000

def batchF : List Roots :=
  [⟨0,2,2,3,3⟩, ⟨1,2,2,3,3⟩, ⟨2,2,2,3,3⟩, ⟨0,0,3,3,3⟩, ⟨0,1,3,3,3⟩, ⟨1,1,3,3,3⟩, ⟨0,2,3,3,3⟩, ⟨1,2,3,3,3⟩]

private theorem scan02233 : scan ⟨0,2,2,3,3⟩ = true := by decide +kernel
private theorem scan12233 : scan ⟨1,2,2,3,3⟩ = true := by decide +kernel
private theorem scan22233 : scan ⟨2,2,2,3,3⟩ = true := by decide +kernel
private theorem scan00333 : scan ⟨0,0,3,3,3⟩ = true := by decide +kernel
private theorem scan01333 : scan ⟨0,1,3,3,3⟩ = true := by decide +kernel
private theorem scan11333 : scan ⟨1,1,3,3,3⟩ = true := by decide +kernel
private theorem scan02333 : scan ⟨0,2,3,3,3⟩ = true := by decide +kernel
private theorem scan12333 : scan ⟨1,2,3,3,3⟩ = true := by decide +kernel

theorem verifiedF : batchF.all scan = true := by
  simp only [batchF, List.all_cons, List.all_nil,
    scan02233, scan12233, scan22233, scan00333, scan01333, scan11333, scan02333, scan12333, Bool.and_self]

end Erdos699.Peaks.Eight.Quint.FiveScan
