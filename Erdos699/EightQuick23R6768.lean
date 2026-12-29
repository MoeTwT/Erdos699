module

public import Erdos699.EightResidualSphere
public import Erdos699.EightGenusVariableLoss

/-! # Degree 23 and row orders (6, 7, 6, 8) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full23
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def extras6768_00000000 : List Extra :=
  []

private def cert6768_00000000 : Cut.Price.Proof :=
    .cut [26,0,0,0,1,-2,1,1,-2,-2,1,1,0,0,0,1,0,0,0,0,0,0,-1,1,0,0,0,1,-1,-1,2,-1,-1,-1,-1,2,-1] ⟨856240,4200,0,[3564496,731080,-47880,947380,-133056,342356,705420,150820,-1807448,713624,2074816,-2026092,-1807448,713624,2074816,-2026092,-935654,533698,0,-32206,-935654,533698,0,-32206,-514920,300370,-42910],[(0,3145)]⟩ (
    .done ⟨186100,630,0,[-863548,-219880,-40320,-261240,-16312,-102323,-183000,-61395,427994,-139702,-436928,454586,427994,-139702,-436928,454586,202512,-116494,0,6913,202512,-116494,0,6913,110760,-64610,9230],[(0,185470)]⟩)

theorem blocked6768_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨23,6,7,6,8⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras6768_00000000) (cert:=cert6768_00000000) (by decide +kernel)

private def masks6768 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩)]

theorem complete6768 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨23,6,7,6,8⟩ u v)
    (_hv : Full18.Possible 23 μ) (_hr' : ResidualCheck.Necessary 23 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨23,6,7,6,8⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨23,6,7,6,8⟩ = masks6768 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks6768, Conditions 36 μ ⟨23,6,7,6,8⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks6768,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact fun h => blocked6768_00000000 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full23
