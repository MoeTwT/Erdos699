module

public import Erdos699.EightResidualSphere
public import Erdos699.EightGenusVariableLoss

/-! # Degree 27 and row orders (9, 8, 8, 7) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full27
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def extras9887_00000000 : List Extra :=
  []

private def cert9887_00000000 : Cut.Price.Proof :=
    .done ⟨26300,26300,0,[-2070560,-1245392,-1018972,-1138812,-901388,-609000,-639106,-570906,824880,214384,307228,300332,824880,214384,307228,300332,-50033,-5189,0,-3447,-50033,-5189,0,-3447,-2400,1400,-200],[]⟩

theorem blocked9887_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨27,9,8,8,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras9887_00000000) (cert:=cert9887_00000000) (by decide +kernel)

private def masks9887 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩)]

theorem complete9887 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨27,9,8,8,7⟩ u v)
    (_hv : Full18.Possible 27 μ) (_hr' : ResidualCheck.Necessary 27 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨27,9,8,8,7⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨27,9,8,8,7⟩ = masks9887 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks9887, Conditions 36 μ ⟨27,9,8,8,7⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks9887,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact fun h => blocked9887_00000000 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full27
