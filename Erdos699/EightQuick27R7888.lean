module

public import Erdos699.EightResidualSphere
public import Erdos699.EightGenusVariableLoss

/-! # Degree 27 and row orders (7, 8, 8, 8) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full27
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def extras7888_00000000 : List Extra :=
  []

private def cert7888_00000000 : Cut.Price.Proof :=
    .done ⟨38430,38430,0,[-2697988,-1705800,-1339380,-1545240,-1213452,-745308,-843440,-746490,1041554,304008,402742,346276,1041554,304008,402742,346276,-52413,-7739,0,-3677,-52413,-7739,0,-3677,-19680,11480,-1640],[]⟩

theorem blocked7888_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨27,7,8,8,8⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras7888_00000000) (cert:=cert7888_00000000) (by decide +kernel)

private def extras7888_00000001 : List Extra :=
  [.tangent true (13),.hit true 7 1]

private def cert7888_00000001 : Cut.Price.Proof :=
    .cut [-6,0,0,0,1,-1,0,-1,1,-1,2,2,2,-1,-1,-1,-1,0,0,0,0,0,-3,-1,1,1,1,1,-1,1,-1,2,-2,0,0,2,2] ⟨2000,70,0,[2928,-1617,-324,1571,-6053,566,4621,-2743,-1995,5882,-2225,-132,-2050,2664,-3263,-932,2799,-686,0,148,327,0,0,0,-4298,2069,-322],[(1,4)]⟩ (
    .done ⟨2000,53,0,[-11450,-4212,-4321,-6711,1714,-3099,-7345,148,5312,-4411,3434,1364,5294,-713,3881,2452,-2803,619,0,-152,-383,0,0,0,4153,-1999,312],[(0,1915),(2,2),(3,30)]⟩)

theorem blocked7888_00000001 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨27,7,8,8,8⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras7888_00000001) (cert:=cert7888_00000001) (by decide +kernel)

private def masks7888 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩),
    (⟨0,0,0,0⟩,⟨0,0,0,1⟩)]

theorem complete7888 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨27,7,8,8,8⟩ u v)
    (_hv : Full18.Possible 27 μ) (_hr' : ResidualCheck.Necessary 27 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨27,7,8,8,8⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨27,7,8,8,8⟩ = masks7888 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks7888, Conditions 36 μ ⟨27,7,8,8,8⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks7888,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact fun h => blocked7888_00000000 h
  · exact fun h => blocked7888_00000001 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full27
