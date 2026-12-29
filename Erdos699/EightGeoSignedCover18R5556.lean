module

public import Erdos699.EightGenusLosses
public import Erdos699.EightGeoSignedD18R5556P0

/-! # The complete list of axis deficits for orders 5556 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Eighteen
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

private def masks5556 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,1⟩)]

theorem complete5556 : Complete 25 ⟨18,5,5,5,6⟩ := by
  apply cover _ (by decide) (L:=masks5556) (by decide +kernel)
  intro x hx
  simp only [masks5556,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact @blocked5556_00000000
  · exact @blocked5556_00000001

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Eighteen
