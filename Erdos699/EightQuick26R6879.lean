module

public import Erdos699.EightResidualSphere
public import Erdos699.EightGenusVariableLoss

/-! # Degree 26 and row orders (6, 8, 7, 9) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full26
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def extras6879_00000000 : List Extra :=
  []

private def cert6879_00000000 : Cut.Price.Proof :=
    .cut [30,0,0,0,1,-2,1,1,-2,-2,1,1,0,0,0,1,0,0,0,0,0,0,-1,1,0,0,0,1,-1,-1,2,-1,-1,-1,-1,2,-1] ⟨13060,135,0,[48814,7600,-3840,11280,-4574,3614,8880,780,-25352,11686,32624,-30188,-25352,11686,32624,-30188,-14391,8137,0,-499,-14391,8137,0,-499,-7800,4550,-650],[]⟩ (
    .done ⟨4145,25,0,[-19978,-5460,-1350,-6290,-732,-2508,-4330,-1600,9814,-2957,-9608,10201,9814,-2957,-9608,10201,4497,-2594,0,153,4497,-2594,0,153,2460,-1435,205],[(0,4120)]⟩)

theorem blocked6879_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨26,6,8,7,9⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras6879_00000000) (cert:=cert6879_00000000) (by decide +kernel)

private def masks6879 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩)]

theorem complete6879 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨26,6,8,7,9⟩ u v)
    (_hv : Full18.Possible 26 μ) (_hr' : ResidualCheck.Necessary 26 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨26,6,8,7,9⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨26,6,8,7,9⟩ = masks6879 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks6879, Conditions 36 μ ⟨26,6,8,7,9⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks6879,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact fun h => blocked6879_00000000 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full26
