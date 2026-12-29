module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 7, oriented free sections 52 through 54 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair51 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,2,0,5,0,0,0,0⟩

private theorem row51_0 : suffix 7 pair51 0 = true := by decide +kernel

private theorem row51 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,2,0,5,0,0,0,0⟩ = true :=
  checked_row (row51_0)

private def pair52 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨1,0,1,5,0,0,0,0⟩

private theorem row52_0 : suffix 7 pair52 0 = true := by decide +kernel

private theorem row52 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨1,0,1,5,0,0,0,0⟩ = true :=
  checked_row (row52_0)

private def pair53 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,1,1,5,0,0,0,0⟩

private theorem row53_0 : suffix 7 pair53 0 = true := by decide +kernel

private theorem row53 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,1,1,5,0,0,0,0⟩ = true :=
  checked_row (row53_0)

theorem batch7_17 :
    [⟨0,2,0,5,0,0,0,0⟩, ⟨1,0,1,5,0,0,0,0⟩, ⟨0,1,1,5,0,0,0,0⟩].all
      (scanOne sixth7 seventh7 7 (rapidOccupied 7)) = true := by
  simp only [List.all_cons, List.all_nil, row51, row52, row53, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
