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

private def extras8757_00000000 : List Extra :=
  [.hit false 7 1,.hit true 7 1]

private def cert8757_00000000 : Cut.Price.Proof :=
    .cut [23,0,0,0,1,-2,1,1,-2,-2,1,1,0,0,0,1,0,0,0,0,0,0,-1,1,0,0,0,1,-1,-1,2,-1,-1,-1,-1,2,-1] ⟨38848,111,0,[166470,36118,268,45866,-3614,16895,33370,8517,-83790,31686,93814,-92912,-83790,31686,93814,-92912,-42557,24313,0,-1462,-42557,24313,0,-1462,-23136,13496,-1928],[]⟩ (
    .done ⟨395976,1116,0,[-1815456,-459994,-78300,-547474,-28848,-214973,-384994,-125047,902148,-294416,-932120,964070,902148,-294416,-932120,964070,431555,-247625,0,14748,431555,-247625,0,14748,235404,-137319,19617],[(0,393712),(2,574),(3,574)]⟩)

theorem blocked8757_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨22,8,7,5,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras8757_00000000) (cert:=cert8757_00000000) (by decide +kernel)

private def masks8757 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩)]

theorem complete8757 : Complete 36 ⟨22,8,7,5,7⟩ := by
  apply cover _ (by decide) (L:=masks8757) (by decide +kernel)
  intro x hx
  simp only [masks8757,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact @blocked8757_00000000

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full22
