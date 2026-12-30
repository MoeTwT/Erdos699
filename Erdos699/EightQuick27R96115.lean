module

public import Erdos699.EightResidualSphere
public import Erdos699.EightGenusVariableLoss

/-! # Degree 27 and row orders (9, 6, 11, 5) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full27
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def extras96115_00000000 : List Extra :=
  []

private def cert96115_00000000 : Cut.Price.Proof :=
    .done ⟨5034,5034,0,[-773764,-17136,195196,-219500,-176772,-117316,-121034,-107382,331508,-468880,543956,-92004,331508,-468880,543956,-92004,-197339,60201,0,-6417,-197339,60201,0,-6417,-1800,1050,-150],[]⟩

theorem blocked96115_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨27,9,6,11,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras96115_00000000) (cert:=cert96115_00000000) (by decide +kernel)

private def masks96115 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩)]

theorem complete96115 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨27,9,6,11,5⟩ u v)
    (_hv : Full18.Possible 27 μ) (_hr' : ResidualCheck.Necessary 27 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨27,9,6,11,5⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨27,9,6,11,5⟩ = masks96115 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks96115, Conditions 36 μ ⟨27,9,6,11,5⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks96115,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact fun h => blocked96115_00000000 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full27
