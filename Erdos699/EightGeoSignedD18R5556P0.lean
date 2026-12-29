module

public import Erdos699.EightGenusRules

/-!
# Rounding certificates for axis deficits
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Eighteen
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

private def extras5556_00000000 : List Extra :=
  []

private def cert5556_00000000 : Cut.Price.Proof :=
    .done ⟨61930,61930,371580,[-2254668,-1389160,-1237140,-1382200,-1084052,-830368,-827400,-806650,879614,207558,293462,393446,879614,207558,293462,393446,-50193,-12429,0,-4177,-50193,-12429,0,-4177,-3360,1960,-280],[]⟩

theorem blocked5556_00000000 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,5,5,5,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras5556_00000000) (cert:=cert5556_00000000) (by decide +kernel)

private def extras5556_00000001 : List Extra :=
  [.tangent true (13)]

private def cert5556_00000001 : Cut.Price.Proof :=
    .done ⟨200,194,1163,[-6387,-4144,-3366,-3819,-3236,-2324,-2299,-2244,2215,849,457,966,2233,1354,193,1302,-37,-65,0,-9,-52,0,0,0,-6,-1,2],[(1,6)]⟩

theorem blocked5556_00000001 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,5,5,5,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras5556_00000001) (cert:=cert5556_00000001) (by decide +kernel)

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Eighteen
