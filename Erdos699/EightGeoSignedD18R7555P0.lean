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

private def extras7555_00000000 : List Extra :=
  []

private def cert7555_00000000 : Cut.Price.Proof :=
    .done ⟨11650,11650,69900,[-406156,-259720,-218740,-253480,-197204,-151456,-151880,-147610,156478,49926,37654,76422,156478,49926,37654,76422,-3681,-4253,0,-609,-3681,-4253,0,-609,480,-280,40],[]⟩

theorem blocked7555_00000000 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,7,5,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras7555_00000000) (cert:=cert7555_00000000) (by decide +kernel)

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Eighteen
