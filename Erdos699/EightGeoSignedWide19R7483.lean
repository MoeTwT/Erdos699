module

public import Erdos699.EightGenusRules
public import Erdos699.EightGenusLosses

/-!
# Rounding certificates for axis deficits
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full19
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

private def extras7483_00000000 : List Extra :=
  []

private def cert7483_00000000 : Cut.Price.Proof :=
    .done ⟨971,0,0,[-1680,1386,2130,198,144,280,216,147,840,-2895,2604,-939,840,-2895,2604,-939,-1092,353,0,-35,-1092,353,0,-35,-36,21,-3],[]⟩

theorem blocked7483_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨19,7,4,8,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras7483_00000000) (cert:=cert7483_00000000) (by decide +kernel)

private def masks7483 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩)]

theorem complete7483 : Complete 36 ⟨19,7,4,8,3⟩ := by
  apply cover _ (by decide) (L:=masks7483) (by decide +kernel)
  intro x hx
  simp only [masks7483,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact @blocked7483_00000000

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full19
