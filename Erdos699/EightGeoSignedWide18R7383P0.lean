module

public import Erdos699.EightGenusRules

/-!
# Rounding certificates for axis deficits
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full18
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

private def extras7383_00000000 : List Extra :=
  []

private def cert7383_00000000 : Cut.Price.Proof :=
    .done ⟨2282,0,0,[-1680,1386,2130,198,144,280,216,147,840,-2895,2604,-939,840,-2895,2604,-939,-1092,353,0,-35,-1092,353,0,-35,-36,21,-3],[]⟩

theorem blocked7383_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨18,7,3,8,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras7383_00000000) (cert:=cert7383_00000000) (by decide +kernel)

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full18
