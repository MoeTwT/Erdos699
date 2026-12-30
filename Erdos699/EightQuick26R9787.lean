module

public import Erdos699.EightResidualSphere
public import Erdos699.EightGenusVariableLoss

/-! # Degree 26 and row orders (9, 7, 8, 7) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full26
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def extras9787_00000000 : List Extra :=
  []

private def cert9787_00000000 : Cut.Price.Proof :=
    .done ⟨6210,6210,0,[-465408,-275720,-226240,-256740,-203032,-134519,-142170,-126625,183024,43638,71412,66576,183024,43638,71412,66576,-13073,-369,0,-822,-13073,-369,0,-822,-1260,735,-105],[]⟩

theorem blocked9787_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨26,9,7,8,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras9787_00000000) (cert:=cert9787_00000000) (by decide +kernel)

private def masks9787 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩)]

theorem complete9787 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨26,9,7,8,7⟩ u v)
    (_hv : Full18.Possible 26 μ) (_hr' : ResidualCheck.Necessary 26 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨26,9,7,8,7⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨26,9,7,8,7⟩ = masks9787 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks9787, Conditions 36 μ ⟨26,9,7,8,7⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks9787,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact fun h => blocked9787_00000000 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full26
