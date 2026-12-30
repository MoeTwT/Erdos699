module

public import Erdos699.EightResidualSphere
public import Erdos699.EightGenusVariableLoss

/-! # Degree 27 and row orders (9, 10, 5, 9) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full27
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def extras91059_00000000 : List Extra :=
  [.hit false 7 1,.hit true 7 1]

private def cert91059_00000000 : Cut.Price.Proof :=
    .cut [25,0,0,0,1,-2,1,1,-2,-2,1,1,0,0,0,1,0,0,0,0,0,0,-1,1,0,0,0,1,-1,-1,2,-1,-1,-1,-1,2,-1] ⟨21332,54,0,[90864,19048,-460,24560,-2480,8912,17984,4342,-45702,17872,51514,-50752,-45702,17872,51514,-50752,-23259,13311,0,-799,-23259,13311,0,-799,-12744,7434,-1062],[]⟩ (
    .done ⟨528340,990,0,[-2405632,-622150,-115020,-732030,-42508,-289382,-516090,-163320,1197866,-377668,-1232612,1277234,1197866,-377668,-1232612,1277234,573483,-328261,0,19627,573483,-328261,0,19627,314700,-183575,26225],[(0,521050),(2,3150),(3,3150)]⟩)

theorem blocked91059_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨27,9,10,5,9⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras91059_00000000) (cert:=cert91059_00000000) (by decide +kernel)

private def masks91059 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩)]

theorem complete91059 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨27,9,10,5,9⟩ u v)
    (_hv : Full18.Possible 27 μ) (_hr' : ResidualCheck.Necessary 27 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨27,9,10,5,9⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨27,9,10,5,9⟩ = masks91059 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks91059, Conditions 36 μ ⟨27,9,10,5,9⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks91059,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact fun h => blocked91059_00000000 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full27
