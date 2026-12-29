module

public import Erdos699.EightGeoSignedLosses
public import Erdos699.EightGeoSignedD16R6454P0

/-! # The complete list of axis deficits for orders 6454 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Sixteen
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

private def masks6454 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,1⟩)]

theorem complete6454 : Complete ⟨16,6,4,5,4⟩ := by
  apply cover _ (by decide) (L:=masks6454) (by decide +kernel)
  intro x hx
  simp only [masks6454,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact @blocked6454_00000000
  · exact @blocked6454_00000001
  · exact @blocked6454_00000002
  · exact @blocked6454_00000010
  · exact @blocked6454_00010001

end Erdos699.Peaks.Eight.Quint.Geo.Sixteen
