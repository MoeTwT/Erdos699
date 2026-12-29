module

public import Erdos699.EightGenusLosses
public import Erdos699.EightGeoSignedWide18R7383P0

/-! # The complete list of axis deficits for orders 7383 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full18
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

private def masks7383 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩)]

theorem complete7383 : Complete 36 ⟨18,7,3,8,3⟩ := by
  apply cover _ (by decide) (L:=masks7383) (by decide +kernel)
  intro x hx
  simp only [masks7383,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact @blocked7383_00000000

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full18
