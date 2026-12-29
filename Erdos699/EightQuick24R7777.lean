module

public import Erdos699.EightResidualSphere
public import Erdos699.EightGenusVariableLoss

/-! # Degree 24 and row orders (7, 7, 7, 7) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full24
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def extras7777_00000000 : List Extra :=
  []

private def cert7777_00000000 : Cut.Price.Proof :=
    .cut [31,0,0,0,1,-2,1,1,-2,-2,1,1,0,0,0,1,0,0,0,0,0,0,-1,1,0,0,0,1,-1,-1,2,-1,-1,-1,-1,2,-1] ⟨67332,343,0,[275510,55420,-5366,72716,-11910,25716,54102,11404,-140156,55718,164848,-159356,-140156,55718,164848,-159356,-74246,42162,0,-2562,-74246,42162,0,-2562,-40200,23450,-3350],[]⟩ (
    .done ⟨97230,940,0,[-489348,-138710,-40960,-158570,-26952,-64818,-107490,-42750,238094,-68352,-221148,242046,238094,-68352,-221148,242046,104407,-60669,0,3533,104407,-60669,0,3533,57180,-33355,4765],[(0,96290)]⟩)

theorem blocked7777_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨24,7,7,7,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras7777_00000000) (cert:=cert7777_00000000) (by decide +kernel)

private def extras7777_00000001 : List Extra :=
  [.tangent true (11),.tangent true (12),.hit true 7 1]

private def cert7777_00000001 : Cut.Price.Proof :=
    .cut [-5,0,0,0,1,-1,0,-1,1,-1,2,2,2,-1,-1,-1,-1,0,0,0,0,0,-3,-1,1,1,1,1,-1,1,-1,2,-2,0,0,2,2] ⟨2000,34,0,[6013,477,1427,3446,-4610,1487,5772,-2011,-3232,5409,-2976,-391,-3262,2040,-3585,-1418,2949,-728,0,155,354,0,0,0,-4392,2127,-329],[(0,92),(2,2)]⟩ (
    .done ⟨200000,3343,0,[-967980,-315346,-344334,-564942,231338,-264281,-670342,58364,460557,-444910,325818,106476,460622,-100121,355822,219089,-275644,63517,0,-14738,-36711,0,0,0,403821,-194855,30236],[(0,185833),(1,5050),(2,235),(4,5539)]⟩)

theorem blocked7777_00000001 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨24,7,7,7,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras7777_00000001) (cert:=cert7777_00000001) (by decide +kernel)

private def masks7777 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩),
    (⟨0,0,0,0⟩,⟨0,0,0,1⟩)]

theorem complete7777 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨24,7,7,7,7⟩ u v)
    (_hv : Full18.Possible 24 μ) (_hr' : ResidualCheck.Necessary 24 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨24,7,7,7,7⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨24,7,7,7,7⟩ = masks7777 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks7777, Conditions 36 μ ⟨24,7,7,7,7⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks7777,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact fun h => blocked7777_00000000 h
  · exact fun h => blocked7777_00000001 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full24
