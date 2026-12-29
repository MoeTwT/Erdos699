module

public import Erdos699.EightGeoSignedLosses
public import Erdos699.EightGeoSignedD16R5373P0

/-! # The complete list of axis deficits for orders 5373 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Sixteen
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

private def masks5373 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,1⟩)]

theorem complete5373 : Complete ⟨16,5,3,7,3⟩ := by
  apply cover _ (by decide) (L:=masks5373) (by decide +kernel)
  intro x hx
  simp only [masks5373,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact @blocked5373_00000000
  · exact @blocked5373_00000001

end Erdos699.Peaks.Eight.Quint.Geo.Sixteen
