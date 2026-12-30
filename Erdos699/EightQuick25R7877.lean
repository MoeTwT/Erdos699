module

public import Erdos699.EightResidualSphere
public import Erdos699.EightGenusVariableLoss

/-! # Degree 25 and row orders (7, 8, 7, 7) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full25
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def extras7877_00000000 : List Extra :=
  []

private def cert7877_00000000 : Cut.Price.Proof :=
    .cut [31,0,0,0,1,-2,1,1,-2,-2,1,1,0,0,0,1,0,0,0,0,0,0,-1,1,0,0,0,1,-1,-1,2,-1,-1,-1,-1,2,-1] ⟨138502,705,0,[566758,112612,-11018,149596,-24482,52909,111300,23469,-288314,114606,339084,-327798,-288314,114606,339084,-327798,-152723,86727,0,-5270,-152723,86727,0,-5270,-82692,48237,-6891],[]⟩ (
    .done ⟨296490,1260,0,[-1394324,-364800,-73020,-426780,-35016,-169534,-297580,-103035,688342,-218136,-696244,727388,688342,-218136,-696244,727388,323646,-186082,0,11039,323646,-186082,0,11039,175560,-102410,14630],[(0,295230)]⟩)

theorem blocked7877_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨25,7,8,7,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras7877_00000000) (cert:=cert7877_00000000) (by decide +kernel)

private def extras7877_00000001 : List Extra :=
  [.tangent true (12),.tangent true (13),.hit true 7 1]

private def cert7877_00000001 : Cut.Price.Proof :=
    .cut [-7,0,0,0,1,-1,0,-1,1,-1,2,2,2,-1,-1,-1,-1,0,0,0,0,0,-3,-1,1,1,1,1,-1,1,-1,2,-2,0,0,2,2] ⟨20000,351,0,[60907,5022,14974,34776,-45694,15121,58323,-20199,-32991,54446,-31104,-3532,-32827,19954,-36558,-14236,30072,-7506,0,1567,3503,0,0,0,-44221,21461,-3309],[(0,1132),(2,24)]⟩ (
    .done ⟨2000,30,0,[-9565,-3006,-3306,-5572,2561,-2572,-6726,685,4588,-4646,3247,1052,4557,-1093,3567,2165,-2806,645,0,-150,-370,0,0,0,4112,-1982,307],[(0,1904),(1,37),(2,2),(4,27)]⟩)

theorem blocked7877_00000001 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨25,7,8,7,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras7877_00000001) (cert:=cert7877_00000001) (by decide +kernel)

private def masks7877 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩),
    (⟨0,0,0,0⟩,⟨0,0,0,1⟩)]

theorem complete7877 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨25,7,8,7,7⟩ u v)
    (_hv : Full18.Possible 25 μ) (_hr' : ResidualCheck.Necessary 25 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨25,7,8,7,7⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨25,7,8,7,7⟩ = masks7877 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks7877, Conditions 36 μ ⟨25,7,8,7,7⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks7877,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact fun h => blocked7877_00000000 h
  · exact fun h => blocked7877_00000001 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full25
