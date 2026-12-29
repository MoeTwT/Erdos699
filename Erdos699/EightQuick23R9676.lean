module

public import Erdos699.EightResidualSphere
public import Erdos699.EightGenusVariableLoss

/-! # Degree 23 and row orders (9, 6, 7, 6) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full23
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def extras9676_00000000 : List Extra :=
  []

private def cert9676_00000000 : Cut.Price.Proof :=
    .done ⟨65577,65577,0,[-4469618,-2717778,-2238396,-2571174,-2049312,-1334540,-1421314,-1260402,1775770,431316,873058,624038,1775770,431316,873058,624038,-138903,7051,0,-7311,-138903,7051,0,-7311,-27168,15848,-2264],[]⟩

theorem blocked9676_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨23,9,6,7,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras9676_00000000) (cert:=cert9676_00000000) (by decide +kernel)

private def masks9676 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩)]

theorem complete9676 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨23,9,6,7,6⟩ u v)
    (_hv : Full18.Possible 23 μ) (_hr' : ResidualCheck.Necessary 23 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨23,9,6,7,6⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨23,9,6,7,6⟩ = masks9676 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks9676, Conditions 36 μ ⟨23,9,6,7,6⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks9676,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact fun h => blocked9676_00000000 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full23
