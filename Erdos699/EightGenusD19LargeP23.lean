module

public import Erdos699.EightGenusRadix
public import Erdos699.EightGenusVariableLoss

/-! # Degree nineteen with at most twenty-five marks -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Nineteen
set_option Elab.async false
set_option maxHeartbeats 65000000
set_option maxRecDepth 40000

private def extras5655_01011000 : List Extra :=
  [.hit false 6 0,.zero true (5),.zero true (6),.zero true (7)]

private def cert5655_01011000 : Cut.Price.Proof :=
  .cut [0,0,0,0,0,0,0,0,0,0,0,-1,0,1,0,-1,0,0,0,0,0,0,2,0,-1,-2,-1,0,2,-1,0,1,1,1,1,0,-1] ⟨2000,465,2792,[-16590,-12356,-10058,-11626,-7211,-6308,-10031,-4031,6418,4446,2487,2130,6449,2355,2350,2635,0,0,0,0,20,4494,-2616,386],[(1,750),(3,17),(4,14)]⟩ (
    .done ⟨948159,34328,205968,[-1323856,-1068288,-1020164,-796180,-1591732,-556944,1162008,-1529840,509808,419632,437908,-4364,539424,293612,423316,24184,0,0,0,0,5548,-2062656,1204516,-171852],[(0,875956),(1,15995),(2,19072),(3,2808)]⟩)

theorem blocked5655_01011000 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,5,6,5,5⟩ ⟨0,1,0,1⟩ ⟨1,0,0,0⟩) : False :=
  impossible h (ws:=extras5655_01011000) (cert:=cert5655_01011000) (by decide +kernel)

private def extras5655_10001000 : List Extra :=
  [.zero false (8),.zero false (9),.zero true (8),.zero true (9)]

private def cert5655_10001000 : Cut.Price.Proof :=
  .done ⟨8800,7714,46284,[-300544,-212772,-166264,-188650,-152516,-114562,-113870,-108646,119416,40746,36952,56664,119416,40746,36952,56664,-1913,-1913,588,-343,49],[(1,496),(2,47),(3,496),(4,47)]⟩

theorem blocked5655_10001000 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,5,6,5,5⟩ ⟨1,0,0,0⟩ ⟨1,0,0,0⟩) : False :=
  impossible h (ws:=extras5655_10001000) (cert:=cert5655_10001000) (by decide +kernel)

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Nineteen
