module

public import Erdos699.EightQuick27R81059P0
public import Erdos699.EightQuick27R81059P1
public import Erdos699.EightQuick27R81059P2
public import Erdos699.EightQuick27R81059P3
public import Erdos699.EightQuick27R81059P4
public import Erdos699.EightGenusVariableLoss

/-! # Degree 27 and row orders (8, 10, 5, 9) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full27
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def masks81059 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩),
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

theorem complete81059 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨27,8,10,5,9⟩ u v)
    (hv : Full18.Possible 27 μ) (hr' : ResidualCheck.Necessary 27 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨27,8,10,5,9⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨27,8,10,5,9⟩ = masks81059 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks81059, Conditions 36 μ ⟨27,8,10,5,9⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks81059,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun h => blocked81059_00000000 h
  · exact fun h => blocked81059_00000001 h
  · exact fun h => blocked81059_00000002 h
  · exact fun h => blocked81059_00000003 h
  · exact fun h => blocked81059_00000004 h
  · exact fun h => blocked81059_00000010 h
  · exact fun h => blocked81059_00000011 h
  · exact fun h => blocked81059_00000012 h
  · exact fun h => blocked81059_00000020 h
  · exact fun h => blocked81059_00000100 h
  · exact fun h => blocked81059_00000101 h
  · exact fun h => blocked81059_00001000 h
  · exact fun h => blocked81059_00010001 h
  · exact fun h => blocked81059_00010002 h
  · exact fun h => blocked81059_00010003 h
  · exact fun h => blocked81059_00010010 h
  · exact fun h => closed81059_00010011 h hv hr'
  · exact fun h => blocked81059_00010100 h
  · exact fun h => blocked81059_00020002 h
  · exact fun h => blocked81059_00020010 h
  · exact fun h => blocked81059_00100010 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full27
