module

public import Erdos699.EightResidualSphere
public import Erdos699.EightGenusVariableLoss

/-! # Degree 27 and row orders (7, 9, 6, 10) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full27
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def extras79610_00000000 : List Extra :=
  []

private def cert79610_00000000 : Cut.Price.Proof :=
    .cut [27,0,0,0,1,-2,1,1,-2,-2,1,1,0,0,0,1,0,0,0,0,0,0,-1,1,0,0,0,1,-1,-1,2,-1,-1,-1,-1,2,-1] ⟨933440,3150,0,[3926012,806020,-43000,1050380,-126692,383072,773820,178990,-1981906,784288,2257862,-2216724,-1981906,784288,2257862,-2216724,-1018593,582121,0,-35037,-1018593,582121,0,-35037,-556440,324590,-46370],[]⟩ (
    .done ⟨70120,210,0,[-325108,-84100,-15960,-99120,-6712,-39023,-69360,-23535,161294,-51382,-165248,171686,161294,-51382,-165248,171686,76782,-44044,0,2623,76782,-44044,0,2623,41640,-24290,3470],[(0,69910)]⟩)

theorem blocked79610_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨27,7,9,6,10⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras79610_00000000) (cert:=cert79610_00000000) (by decide +kernel)

private def masks79610 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩)]

theorem complete79610 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨27,7,9,6,10⟩ u v)
    (_hv : Full18.Possible 27 μ) (_hr' : ResidualCheck.Necessary 27 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨27,7,9,6,10⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨27,7,9,6,10⟩ = masks79610 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks79610, Conditions 36 μ ⟨27,7,9,6,10⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks79610,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact fun h => blocked79610_00000000 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full27
