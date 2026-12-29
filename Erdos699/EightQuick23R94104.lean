module

public import Erdos699.EightResidualSphere
public import Erdos699.EightGenusVariableLoss

/-! # Degree 23 and row orders (9, 4, 10, 4) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full23
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def extras94104_00000000 : List Extra :=
  []

private def cert94104_00000000 : Cut.Price.Proof :=
    .done ⟨1941,0,0,[-1680,1386,2130,198,144,280,216,147,840,-2895,2604,-939,840,-2895,2604,-939,-1092,353,0,-35,-1092,353,0,-35,-36,21,-3],[]⟩

theorem blocked94104_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨23,9,4,10,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras94104_00000000) (cert:=cert94104_00000000) (by decide +kernel)

private def masks94104 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩)]

theorem complete94104 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨23,9,4,10,4⟩ u v)
    (_hv : Full18.Possible 23 μ) (_hr' : ResidualCheck.Necessary 23 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨23,9,4,10,4⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨23,9,4,10,4⟩ = masks94104 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks94104, Conditions 36 μ ⟨23,9,4,10,4⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks94104,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact fun h => blocked94104_00000000 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full23
