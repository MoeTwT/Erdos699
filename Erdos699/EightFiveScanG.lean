module

public import Erdos699.EightFiveScan

/-! # Checking the quintic sections for row three, group G -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.FiveScan

set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 50000

def batchG : List Roots :=
  [⟨2,2,3,3,3⟩, ⟨0,3,3,3,3⟩, ⟨1,3,3,3,3⟩, ⟨2,3,3,3,3⟩]

private theorem scan22333 : scan ⟨2,2,3,3,3⟩ = true := by decide +kernel
private theorem scan03333 : scan ⟨0,3,3,3,3⟩ = true := by decide +kernel
private theorem scan13333 : scan ⟨1,3,3,3,3⟩ = true := by decide +kernel
private theorem scan23333 : scan ⟨2,3,3,3,3⟩ = true := by decide +kernel

theorem verifiedG : batchG.all scan = true := by
  simp only [batchG, List.all_cons, List.all_nil,
    scan22333, scan03333, scan13333, scan23333, Bool.and_self]

end Erdos699.Peaks.Eight.Quint.FiveScan
