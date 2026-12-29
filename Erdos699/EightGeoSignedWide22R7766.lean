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

private def extras7766_00000000 : List Extra :=
  []

private def cert7766_00000000 : Cut.Price.Proof :=
    .cut [27,0,0,0,1,-2,1,1,-2,-2,1,1,0,0,0,1,0,0,0,0,0,0,-1,1,0,0,0,1,-1,-1,2,-1,-1,-1,-1,2,-1] ⟨76256,235,0,[324844,70406,506,89638,-7576,32867,65210,16487,-163832,61863,184212,-182089,-163832,61863,184212,-182089,-83624,47721,0,-2875,-83624,47721,0,-2875,-45396,26481,-3783],[]⟩ (
    .done ⟨47355,171,0,[-218884,-55428,-9546,-65988,-3684,-25826,-46262,-15306,108416,-35592,-111620,115474,108416,-35592,-111620,115474,51600,-29654,0,1762,51600,-29654,0,1762,28164,-16429,2347],[(0,47184)]⟩)

theorem blocked7766_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨22,7,7,6,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras7766_00000000) (cert:=cert7766_00000000) (by decide +kernel)

private def masks7766 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩)]

theorem complete7766 : Complete 36 ⟨22,7,7,6,6⟩ := by
  apply cover _ (by decide) (L:=masks7766) (by decide +kernel)
  intro x hx
  simp only [masks7766,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact @blocked7766_00000000

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full22
