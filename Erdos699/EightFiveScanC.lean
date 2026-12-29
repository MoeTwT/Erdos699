module

public import Erdos699.EightFiveScan

/-! # Checking the quintic sections for row three, group C -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.FiveScan

set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 50000

def batchC : List Roots :=
  [⟨0,2,2,2,2⟩, ⟨1,2,2,2,2⟩, ⟨0,0,0,0,3⟩, ⟨0,0,0,1,3⟩, ⟨0,0,1,1,3⟩, ⟨0,1,1,1,3⟩, ⟨1,1,1,1,3⟩, ⟨0,0,0,2,3⟩]

private theorem scan02222 : scan ⟨0,2,2,2,2⟩ = true := by decide +kernel
private theorem scan12222 : scan ⟨1,2,2,2,2⟩ = true := by decide +kernel
private theorem scan00003 : scan ⟨0,0,0,0,3⟩ = true := by decide +kernel
private theorem scan00013 : scan ⟨0,0,0,1,3⟩ = true := by decide +kernel
private theorem scan00113 : scan ⟨0,0,1,1,3⟩ = true := by decide +kernel
private theorem scan01113 : scan ⟨0,1,1,1,3⟩ = true := by decide +kernel
private theorem scan11113 : scan ⟨1,1,1,1,3⟩ = true := by decide +kernel
private theorem scan00023 : scan ⟨0,0,0,2,3⟩ = true := by decide +kernel

theorem verifiedC : batchC.all scan = true := by
  simp only [batchC, List.all_cons, List.all_nil,
    scan02222, scan12222, scan00003, scan00013, scan00113, scan01113, scan11113, scan00023, Bool.and_self]

end Erdos699.Peaks.Eight.Quint.FiveScan
