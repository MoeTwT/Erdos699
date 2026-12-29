module

public import Erdos699.EightResidualSphere
public import Erdos699.EightGenusVariableLoss

/-! # Degree 23 and row orders (6, 7, 6, 7) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full23
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def extras6767_00101000 : List Extra :=
  [.two false (1),.two false (4),.two false (5),.zero true (5),.zero true (6)]

private def cert6767_00101000 : Cut.Price.Proof :=
    .cut [0,0,0,0,0,0,0,0,0,0,0,-1,0,1,0,-1,0,0,0,0,0,0,2,0,-1,-2,-1,0,2,-1,0,1,1,1,1,0,-1] ⟨20000,67,0,[-6441,-1591,14,-6702,17892,-1378,-41462,22734,2816,-2397,-213,3716,2816,-2397,-213,3716,0,361,0,0,361,47993,-27996,3999],[(2,15),(3,24),(4,14),(5,26)]⟩ (
    .done ⟨2000,27,0,[-2004,-1705,-1610,-1000,-3022,-712,3056,-2883,843,696,780,-98,841,719,652,-57,0,4,0,0,-16,-4607,2687,-384],[(0,1961),(1,10),(2,1)]⟩)

theorem blocked6767_00101000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨23,6,7,6,7⟩ ⟨0,0,1,0⟩ ⟨1,0,0,0⟩) : False :=
  impossible h (ws:=extras6767_00101000) (cert:=cert6767_00101000) (by decide +kernel)

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full23
