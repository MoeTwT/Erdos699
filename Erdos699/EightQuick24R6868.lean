module

public import Erdos699.EightResidualSphere
public import Erdos699.EightGenusVariableLoss

/-! # Degree 24 and row orders (6, 8, 6, 8) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full24
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def extras6868_00000000 : List Extra :=
  [.hit false 7 1,.hit true 7 1]

private def cert6868_00000000 : Cut.Price.Proof :=
    .cut [27,0,0,0,1,-2,1,1,-2,-2,1,1,0,0,0,1,0,0,0,0,0,0,-1,1,0,0,0,1,-1,-1,2,-1,-1,-1,-1,2,-1] ⟨27620,120,0,[115576,23720,-1200,30980,-3936,11216,23020,4910,-58508,22984,66696,-65372,-58508,22984,66696,-65372,-30094,17178,0,-1036,-30094,17178,0,-1036,-16680,9730,-1390],[(0,155)]⟩ (
    .done ⟨704085,2100,0,[-3224652,-856170,-175560,-991410,-77448,-394422,-695250,-226860,1599726,-486888,-1631052,1698414,1599726,-486888,-1631052,1698414,760923,-435441,0,26007,760923,-435441,0,26007,414540,-241815,34545],[(0,687330),(1,2195),(2,6230),(3,6230)]⟩)

theorem blocked6868_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨24,6,8,6,8⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras6868_00000000) (cert:=cert6868_00000000) (by decide +kernel)

private def masks6868 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩)]

theorem complete6868 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨24,6,8,6,8⟩ u v)
    (_hv : Full18.Possible 24 μ) (_hr' : ResidualCheck.Necessary 24 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨24,6,8,6,8⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨24,6,8,6,8⟩ = masks6868 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks6868, Conditions 36 μ ⟨24,6,8,6,8⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks6868,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact fun h => blocked6868_00000000 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full24
