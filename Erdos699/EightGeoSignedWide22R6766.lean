module

public import Erdos699.EightGeoSignedWide22R6766P0
public import Erdos699.EightGeoSignedWide22R6766P1
public import Erdos699.EightGeoSignedWide22R6766P2
public import Erdos699.EightGeoSignedWide22R6766P3
public import Erdos699.EightGeoSigned22R6766Orbit00010011

/-! # Complete axis deficits for the degree 22 profile (6,7,6,6) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full22
set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 40000

private def masks6766 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,4⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,2,0⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,1⟩),
   (⟨0,0,0,0⟩,⟨1,0,0,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,1⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,2⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,2⟩,⟨0,0,1,0⟩),
   (⟨0,0,1,0⟩,⟨0,0,1,0⟩)]

theorem complete6766 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨22,6,7,6,6⟩ u v)
    (hv : Full18.Possible 22 μ) : False := by
  have hb := hc.cap
  have hp : (⟨22,6,7,6,6⟩ : CutGrid.Pattern).w ≤ 56 := by decide
  have hm : (u,v) ∈ pairs ⟨22,6,7,6,6⟩ := by
    rw [pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨mem_losses (by omega),mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show pairs ⟨22,6,7,6,6⟩ = masks6766 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks6766, Conditions 36 μ ⟨22,6,7,6,6⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks6766,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun h => blocked6766_00000000 h
  · exact fun h => blocked6766_00000001 h
  · exact fun h => blocked6766_00000002 h
  · exact fun h => blocked6766_00000003 h
  · exact fun h => blocked6766_00000004 h
  · exact fun h => blocked6766_00000010 h
  · exact fun h => blocked6766_00000011 h
  · exact fun h => blocked6766_00000012 h
  · exact fun h => blocked6766_00000020 h
  · exact fun h => blocked6766_00000100 h
  · exact fun h => blocked6766_00000101 h
  · exact fun h => blocked6766_00001000 h
  · exact fun h => blocked6766_00010001 h
  · exact fun h => blocked6766_00010002 h
  · exact fun h => blocked6766_00010003 h
  · exact fun h => blocked6766_00010010 h
  · exact fun h => closed6766_00010011 h hv
  · exact fun h => blocked6766_00010100 h
  · exact fun h => blocked6766_00020002 h
  · exact fun h => blocked6766_00020010 h
  · exact fun h => blocked6766_00100010 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full22
