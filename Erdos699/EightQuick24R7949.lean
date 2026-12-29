module

public import Erdos699.EightResidualSphere
public import Erdos699.EightGenusVariableLoss

/-! # Degree 24 and row orders (7, 9, 4, 9) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full24
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def extras7949_00000000 : List Extra :=
  [.hit false 7 1,.hit true 7 1]

private def cert7949_00000000 : Cut.Price.Proof :=
    .cut [20,0,0,0,1,-2,1,1,-2,-2,1,1,0,0,0,1,0,0,0,0,0,0,-1,1,0,0,0,1,-1,-1,2,-1,-1,-1,-1,2,-1] ⟨39626,87,0,[170724,36974,452,47090,-3526,17402,34208,8814,-85710,32484,95438,-94714,-85710,32484,95438,-94714,-43297,24767,0,-1487,-43297,24767,0,-1487,-23628,13783,-1969],[]⟩ (
    .cut [18,0,0,0,-3,7,-3,1,-2,-2,1,2,-3,2,-3,2,1,-3,2,2,-3,1,-2,-2,3,1,3,-2,-2,1,1,-1,-1,-1,-1,1,1] ⟨3758,3,0,[-36696,18568,-8004,-144,-3558,-1099,7158,-6693,18336,-52470,58456,-20956,18336,-52470,58456,-20956,-26038,8802,0,-847,-26038,8802,0,-847,-9120,5320,-760],[(0,2134)]⟩ (
    .done ⟨246281,357,0,[1731432,-1406328,472836,-206052,206472,-13818,-618600,386844,-867144,3343764,-4152102,1720128,-867144,3343764,-4152102,1720128,1859265,-664635,0,60741,1859265,-664635,0,60741,682416,-398076,56868],[(0,245868),(3,28),(4,28)]⟩))

theorem blocked7949_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨24,7,9,4,9⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras7949_00000000) (cert:=cert7949_00000000) (by decide +kernel)

private def extras7949_00000001 : List Extra :=
  [.hit false 6 0,.hit false 7 1,.tangent true (6),.tangent true (10),.hit true 7 1]

private def cert7949_00000001 : Cut.Price.Proof :=
    .cut [-13,0,0,0,1,-1,0,-1,1,-1,2,2,2,-1,-1,-1,-1,0,0,0,0,0,-3,-1,1,1,1,1,-1,1,-1,2,-2,0,0,2,2] ⟨2000,27,0,[6073,17,981,3197,-4776,1341,5580,-1971,-3159,5871,-2850,-431,-3127,2304,-3249,-1497,2988,-720,0,157,373,0,0,0,-4299,2071,-321],[(1,6),(4,1)]⟩ (
    .done ⟨20000,165,0,[-90366,-30011,-33652,-54362,26253,-25342,-66728,8735,44634,-43598,32785,9846,44413,-9439,36522,20499,-27634,6510,0,-1472,-3424,0,0,0,41667,-20176,3128],[(0,18817),(3,223),(4,21),(6,774)]⟩)

theorem blocked7949_00000001 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨24,7,9,4,9⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras7949_00000001) (cert:=cert7949_00000001) (by decide +kernel)

private def masks7949 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩),
    (⟨0,0,0,0⟩,⟨0,0,0,1⟩)]

theorem complete7949 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨24,7,9,4,9⟩ u v)
    (_hv : Full18.Possible 24 μ) (_hr' : ResidualCheck.Necessary 24 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨24,7,9,4,9⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨24,7,9,4,9⟩ = masks7949 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks7949, Conditions 36 μ ⟨24,7,9,4,9⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks7949,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact fun h => blocked7949_00000000 h
  · exact fun h => blocked7949_00000001 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full24
