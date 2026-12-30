module

public import Erdos699.EightResidualSphere
public import Erdos699.EightGenusVariableLoss

/-! # Degree 25 and row orders (8, 8, 6, 8) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full25
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def extras8868_00000000 : List Extra :=
  []

private def cert8868_00000000 : Cut.Price.Proof :=
    .cut [27,0,0,0,1,-2,1,1,-2,-2,1,1,0,0,0,1,0,0,0,0,0,0,-1,1,0,0,0,1,-1,-1,2,-1,-1,-1,-1,2,-1] ⟨112526,343,0,[476332,101352,-2362,129654,-13192,47154,94886,22966,-240224,92220,273072,-268190,-240224,92220,273072,-268190,-123553,70461,0,-4249,-123553,70461,0,-4249,-67236,39221,-5603],[]⟩ (
    .done ⟨110276,268,0,[-505652,-126956,-20440,-151672,-7190,-59098,-106528,-34648,251218,-83334,-260674,268782,251218,-83334,-260674,268782,120453,-69151,0,4115,120453,-69151,0,4115,65472,-38192,5456],[(0,110008)]⟩)

theorem blocked8868_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨25,8,8,6,8⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras8868_00000000) (cert:=cert8868_00000000) (by decide +kernel)

private def extras8868_00000001 : List Extra :=
  [.tangent true (9),.tangent true (10),.tangent true (13),.hit true 7 1]

private def cert8868_00000001 : Cut.Price.Proof :=
    .cut [-8,0,0,0,1,-1,0,-1,1,-1,2,2,2,-1,-1,-1,-1,0,0,0,0,0,-3,-1,1,1,1,1,-1,1,-1,2,-2,0,0,2,2] ⟨2000,24,0,[6573,700,1584,3683,-4389,1583,5904,-1860,-3441,5488,-3113,-436,-3416,1979,-3490,-1562,3011,-742,0,157,362,0,0,0,-4375,2119,-327],[(0,83),(3,1)]⟩ (
    .cut [-29,0,1,-1,-3,0,2,-2,0,2,-2,0,2,1,-1,-2,0,1,-1,0,0,0,3,0,-2,-1,0,0,3,0,-2,0,3,2,2,-1,-1] ⟨20000,207,0,[-179903,-99931,-51213,-70805,-27897,-51443,-122780,8458,90003,52943,-159112,146548,87418,-17625,60166,33299,53318,-29613,0,883,-6901,0,0,0,80984,-46957,6685],[(0,13204),(1,465),(2,2),(3,37)]⟩ (
    .done ⟨2000,27,0,[9138,6222,1610,1905,3432,2561,6667,-964,-4826,-7758,17624,-12991,-4636,1458,-3239,-1368,-6960,3243,0,-185,407,0,0,0,-5050,3196,-438],[(0,1913),(2,19),(6,41)]⟩))

theorem blocked8868_00000001 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨25,8,8,6,8⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras8868_00000001) (cert:=cert8868_00000001) (by decide +kernel)

private def masks8868 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩),
    (⟨0,0,0,0⟩,⟨0,0,0,1⟩)]

theorem complete8868 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨25,8,8,6,8⟩ u v)
    (_hv : Full18.Possible 25 μ) (_hr' : ResidualCheck.Necessary 25 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨25,8,8,6,8⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨25,8,8,6,8⟩ = masks8868 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks8868, Conditions 36 μ ⟨25,8,8,6,8⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks8868,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact fun h => blocked8868_00000000 h
  · exact fun h => blocked8868_00000001 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full25
