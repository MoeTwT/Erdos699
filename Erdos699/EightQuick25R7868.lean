module

public import Erdos699.EightQuick25R7868P0
public import Erdos699.EightQuick25R7868P1
public import Erdos699.EightQuick25R7868P2
public import Erdos699.EightQuick25R7868P3
public import Erdos699.EightQuick25R7868P4
public import Erdos699.EightQuick25R7868P5
public import Erdos699.EightQuick25R7868P6
public import Erdos699.EightQuick25R7868P7
public import Erdos699.EightGenusVariableLoss

/-! # Degree 25 and row orders (7, 8, 6, 8) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full25
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def masks7868 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩),
    (⟨0,0,0,0⟩,⟨0,0,0,1⟩),
    (⟨0,0,0,0⟩,⟨0,0,0,2⟩),
    (⟨0,0,0,0⟩,⟨0,0,0,3⟩),
    (⟨0,0,0,0⟩,⟨0,0,0,4⟩),
    (⟨0,0,0,0⟩,⟨0,0,1,0⟩),
    (⟨0,0,0,0⟩,⟨0,0,1,1⟩),
    (⟨0,0,0,0⟩,⟨0,0,1,2⟩),
    (⟨0,0,0,0⟩,⟨0,0,2,0⟩),
    (⟨0,0,0,0⟩,⟨0,0,2,1⟩),
    (⟨0,0,0,0⟩,⟨0,1,0,0⟩),
    (⟨0,0,0,0⟩,⟨0,1,0,1⟩),
    (⟨0,0,0,0⟩,⟨0,1,1,0⟩),
    (⟨0,0,0,0⟩,⟨1,0,0,0⟩),
    (⟨0,0,0,1⟩,⟨0,0,0,1⟩),
    (⟨0,0,0,1⟩,⟨0,0,0,2⟩),
    (⟨0,0,0,1⟩,⟨0,0,0,3⟩),
    (⟨0,0,0,1⟩,⟨0,0,1,0⟩),
    (⟨0,0,0,1⟩,⟨0,0,1,1⟩),
    (⟨0,0,0,1⟩,⟨0,0,2,0⟩),
    (⟨0,0,0,1⟩,⟨0,1,0,0⟩),
    (⟨0,0,0,2⟩,⟨0,0,0,2⟩),
    (⟨0,0,0,2⟩,⟨0,0,1,0⟩),
    (⟨0,0,1,0⟩,⟨0,0,1,0⟩),
    (⟨0,0,1,0⟩,⟨0,0,1,1⟩),
    (⟨0,0,1,0⟩,⟨0,1,0,0⟩)]

theorem complete7868 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨25,7,8,6,8⟩ u v)
    (hv : Full18.Possible 25 μ) (hr' : ResidualCheck.Necessary 25 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨25,7,8,6,8⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨25,7,8,6,8⟩ = masks7868 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks7868, Conditions 36 μ ⟨25,7,8,6,8⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks7868,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun h => blocked7868_00000000 h
  · exact fun h => blocked7868_00000001 h
  · exact fun h => blocked7868_00000002 h
  · exact fun h => blocked7868_00000003 h
  · exact fun h => blocked7868_00000004 h
  · exact fun h => blocked7868_00000010 h
  · exact fun h => blocked7868_00000011 h
  · exact fun h => blocked7868_00000012 h
  · exact fun h => blocked7868_00000020 h
  · exact fun h => blocked7868_00000021 h
  · exact fun h => blocked7868_00000100 h
  · exact fun h => blocked7868_00000101 h
  · exact fun h => blocked7868_00000110 h
  · exact fun h => blocked7868_00001000 h
  · exact fun h => blocked7868_00010001 h
  · exact fun h => blocked7868_00010002 h
  · exact fun h => blocked7868_00010003 h
  · exact fun h => blocked7868_00010010 h
  · exact fun h => closed7868_00010011 h hv hr'
  · exact fun h => blocked7868_00010020 h
  · exact fun h => blocked7868_00010100 h
  · exact fun h => blocked7868_00020002 h
  · exact fun h => blocked7868_00020010 h
  · exact fun h => blocked7868_00100010 h
  · exact fun h => closed7868_00100011 h hv hr'
  · exact fun h => blocked7868_00100100 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full25
