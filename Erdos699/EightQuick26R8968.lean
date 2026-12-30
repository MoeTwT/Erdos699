module

public import Erdos699.EightResidualSphere
public import Erdos699.EightGenusVariableLoss

/-! # Degree 26 and row orders (8, 9, 6, 8) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full26
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def extras8968_00000000 : List Extra :=
  []

private def cert8968_00000000 : Cut.Price.Proof :=
    .cut [28,0,0,0,1,-2,1,1,-2,-2,1,1,0,0,0,1,0,0,0,0,0,0,-1,1,0,0,0,1,-1,-1,2,-1,-1,-1,-1,2,-1] ⟨37058,88,0,[158668,34328,304,43636,-3512,16092,31850,8112,-79862,30212,89460,-88610,-79862,30212,89460,-88610,-40595,23187,0,-1395,-40595,23187,0,-1395,-22092,12887,-1841],[]⟩ (
    .done ⟨9556,28,0,[-44096,-11290,-1992,-13356,-808,-5245,-9360,-3121,21880,-7072,-22584,23344,21880,-7072,-22584,23344,10454,-5998,0,357,10454,-5998,0,357,5664,-3304,472],[(0,9528)]⟩)

theorem blocked8968_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨26,8,9,6,8⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras8968_00000000) (cert:=cert8968_00000000) (by decide +kernel)

private def extras8968_00000001 : List Extra :=
  [.tangent true (9),.tangent true (10),.tangent true (11),.hit true 7 1]

private def cert8968_00000001 : Cut.Price.Proof :=
    .cut [-10,0,0,0,1,-1,0,-1,1,-1,2,2,2,-1,-1,-1,-1,0,0,0,0,0,-3,-1,1,1,1,1,-1,1,-1,2,-2,0,0,2,2] ⟨2000,29,0,[6403,525,1507,3549,-4523,1520,5867,-1975,-3386,5497,-3112,-425,-3365,2101,-3585,-1466,3008,-744,0,157,367,0,0,0,-4407,2136,-329],[(0,106),(2,1),(3,1)]⟩ (
    .done ⟨2000,20,0,[-8841,-2627,-3022,-5193,2784,-2412,-6502,860,4322,-4623,3169,958,4282,-1204,3492,2042,-2780,648,0,-148,-360,0,0,0,4094,-1976,306],[(0,1889),(1,51),(2,2),(5,38)]⟩)

theorem blocked8968_00000001 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨26,8,9,6,8⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras8968_00000001) (cert:=cert8968_00000001) (by decide +kernel)

private def masks8968 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩),
    (⟨0,0,0,0⟩,⟨0,0,0,1⟩)]

theorem complete8968 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨26,8,9,6,8⟩ u v)
    (_hv : Full18.Possible 26 μ) (_hr' : ResidualCheck.Necessary 26 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨26,8,9,6,8⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨26,8,9,6,8⟩ = masks8968 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks8968, Conditions 36 μ ⟨26,8,9,6,8⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks8968,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact fun h => blocked8968_00000000 h
  · exact fun h => blocked8968_00000001 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full26
