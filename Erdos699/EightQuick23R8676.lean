module

public import Erdos699.EightQuick23R8676P0
public import Erdos699.EightQuick23R8676P1
public import Erdos699.EightGenusVariableLoss

/-! # Degree 23 and row orders (8, 6, 7, 6) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full23
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def masks8676 : List (Loss × Loss) := [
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

theorem complete8676 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨23,8,6,7,6⟩ u v)
    (_hv : Full18.Possible 23 μ) (_hr' : ResidualCheck.Necessary 23 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨23,8,6,7,6⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨23,8,6,7,6⟩ = masks8676 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks8676, Conditions 36 μ ⟨23,8,6,7,6⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks8676,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun h => blocked8676_00000000 h
  · exact fun h => blocked8676_00000001 h
  · exact fun h => blocked8676_00000002 h
  · exact fun h => blocked8676_00000003 h
  · exact fun h => blocked8676_00000004 h
  · exact fun h => blocked8676_00000010 h
  · exact fun h => blocked8676_00000011 h
  · exact fun h => blocked8676_00000012 h
  · exact fun h => blocked8676_00000020 h
  · exact fun h => blocked8676_00000100 h
  · exact fun h => blocked8676_00000101 h
  · exact fun h => blocked8676_00001000 h
  · exact fun h => blocked8676_00010001 h
  · exact fun h => blocked8676_00010002 h
  · exact fun h => blocked8676_00010003 h
  · exact fun h => blocked8676_00010010 h
  · exact fun h => blocked8676_00010011 h
  · exact fun h => blocked8676_00010100 h
  · exact fun h => blocked8676_00020002 h
  · exact fun h => blocked8676_00020010 h
  · exact fun h => blocked8676_00100010 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full23
