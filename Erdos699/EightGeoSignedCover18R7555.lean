module

public import Erdos699.EightGenusLosses
public import Erdos699.EightGeoSignedD18R7555P0

/-! # The complete list of axis deficits for orders 7555 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Eighteen
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

private def masks7555 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩)]

theorem complete7555 : Complete 25 ⟨18,7,5,5,5⟩ := by
  apply cover _ (by decide) (L:=masks7555) (by decide +kernel)
  intro x hx
  simp only [masks7555,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact @blocked7555_00000000

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Eighteen
