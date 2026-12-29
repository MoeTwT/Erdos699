module

public import Erdos699.EightFiveScan

/-! # Checking the quintic sections for row three, group A -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.FiveScan

set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 50000

def batchA : List Roots :=
  [⟨0,0,0,0,1⟩, ⟨0,0,0,1,1⟩, ⟨0,0,1,1,1⟩, ⟨0,1,1,1,1⟩, ⟨0,0,0,0,2⟩, ⟨0,0,0,1,2⟩, ⟨0,0,1,1,2⟩, ⟨0,1,1,1,2⟩]

private theorem scan00001 : scan ⟨0,0,0,0,1⟩ = true := by decide +kernel
private theorem scan00011 : scan ⟨0,0,0,1,1⟩ = true := by decide +kernel
private theorem scan00111 : scan ⟨0,0,1,1,1⟩ = true := by decide +kernel
private theorem scan01111 : scan ⟨0,1,1,1,1⟩ = true := by decide +kernel
private theorem scan00002 : scan ⟨0,0,0,0,2⟩ = true := by decide +kernel
private theorem scan00012 : scan ⟨0,0,0,1,2⟩ = true := by decide +kernel
private theorem scan00112 : scan ⟨0,0,1,1,2⟩ = true := by decide +kernel
private theorem scan01112 : scan ⟨0,1,1,1,2⟩ = true := by decide +kernel

theorem verifiedA : batchA.all scan = true := by
  simp only [batchA, List.all_cons, List.all_nil,
    scan00001, scan00011, scan00111, scan01111, scan00002, scan00012, scan00112, scan01112, Bool.and_self]

end Erdos699.Peaks.Eight.Quint.FiveScan
