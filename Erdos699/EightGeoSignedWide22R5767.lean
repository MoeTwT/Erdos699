module

public import Erdos699.EightGenusRules
public import Erdos699.EightGenusLosses

/-!
# Rounding certificates for axis deficits
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full22
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

private def extras5767_00000000 : List Extra :=
  []

private def cert5767_00000000 : Cut.Price.Proof :=
    .cut [26,0,0,0,1,-2,1,1,-2,-2,1,1,0,0,0,1,0,0,0,0,0,0,-1,1,0,0,0,1,-1,-1,2,-1,-1,-1,-1,2,-1] ⟨8200,27,0,[34828,7546,-6,9558,-848,3560,6990,1752,-17576,6610,19880,-19604,-17576,6610,19880,-19604,-9018,5140,0,-310,-9018,5140,0,-310,-4884,2849,-407],[]⟩ (
    .done ⟨80545,225,0,[-369256,-92360,-14650,-110440,-4904,-42736,-77760,-25220,183278,-60794,-190606,196212,183278,-60794,-190606,196212,87984,-50498,0,3006,87984,-50498,0,3006,47820,-27895,3985],[(0,80320)]⟩)

theorem blocked5767_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨22,5,7,6,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras5767_00000000) (cert:=cert5767_00000000) (by decide +kernel)

private def extras5767_00000001 : List Extra :=
  [.tangent true (10),.tangent true (11),.hit true 7 1]

private def cert5767_00000001 : Cut.Price.Proof :=
    .cut [6,0,0,0,-1,1,0,1,-1,1,-2,-2,-2,1,1,1,1,0,0,0,0,0,3,1,-1,-1,-1,-1,1,-1,1,-2,2,0,0,-2,-2] ⟨2000,19,0,[-9420,-2795,-3246,-5489,3002,-2516,-6915,1005,4610,-4891,3418,958,4585,-1248,3772,2139,-2971,699,0,-158,-381,0,0,0,4390,-2123,329],[(1,1),(3,49)]⟩ (
    .cut [-26,0,1,-1,-3,0,2,-2,0,2,-2,0,2,1,-1,-2,0,1,-1,0,0,0,3,0,-2,-1,0,0,3,0,-2,0,3,2,2,-1,-1] ⟨2000,17,0,[-11674,-8529,-3207,-3423,-5500,-3438,-7320,-83,5826,9281,-18344,14007,5641,-556,3301,1847,7600,-3494,0,209,-403,0,0,0,4795,-3104,422],[(0,217),(3,3)]⟩ (
    .done ⟨2000,15,0,[8896,4706,1992,3001,969,2478,6632,-1008,-4605,-3100,10181,-8681,-4474,1508,-3444,-1579,-3408,1837,0,-62,399,0,0,0,-4791,2796,-397],[(0,1230),(1,727),(5,28)]⟩))

theorem blocked5767_00000001 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨22,5,7,6,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras5767_00000001) (cert:=cert5767_00000001) (by decide +kernel)

private def masks5767 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,1⟩)]

theorem complete5767 : Complete 36 ⟨22,5,7,6,7⟩ := by
  apply cover _ (by decide) (L:=masks5767) (by decide +kernel)
  intro x hx
  simp only [masks5767,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact @blocked5767_00000000
  · exact @blocked5767_00000001

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full22
