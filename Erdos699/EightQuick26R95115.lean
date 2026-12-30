module

public import Erdos699.EightResidualSphere
public import Erdos699.EightGenusVariableLoss

/-! # Degree 26 and row orders (9, 5, 11, 5) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full26
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def extras95115_00000000 : List Extra :=
  []

private def cert95115_00000000 : Cut.Price.Proof :=
    .done ⟨330,0,0,[-1680,1386,2130,198,144,280,216,147,840,-2895,2604,-939,840,-2895,2604,-939,-1092,353,0,-35,-1092,353,0,-35,-36,21,-3],[]⟩

theorem blocked95115_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨26,9,5,11,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras95115_00000000) (cert:=cert95115_00000000) (by decide +kernel)

private def masks95115 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩)]

theorem complete95115 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨26,9,5,11,5⟩ u v)
    (_hv : Full18.Possible 26 μ) (_hr' : ResidualCheck.Necessary 26 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨26,9,5,11,5⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨26,9,5,11,5⟩ = masks95115 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks95115, Conditions 36 μ ⟨26,9,5,11,5⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks95115,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact fun h => blocked95115_00000000 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full26
