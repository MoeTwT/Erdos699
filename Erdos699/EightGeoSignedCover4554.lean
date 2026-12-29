module

public import Erdos699.EightGeoSignedLosses
public import Erdos699.EightGeoSignedD16R4554P0

/-! # The complete list of axis deficits for orders 4554 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Sixteen
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

private def masks4554 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,1⟩)]

theorem complete4554 : Complete ⟨16,4,5,5,4⟩ := by
  apply cover _ (by decide) (L:=masks4554) (by decide +kernel)
  intro x hx
  simp only [masks4554,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact @blocked4554_00000000
  · exact @blocked4554_00000001

end Erdos699.Peaks.Eight.Quint.Geo.Sixteen
