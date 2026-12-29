module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 7, oriented free sections 37 through 39 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair36 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨1,0,3,3,0,0,0,0⟩

private theorem row36_0 : band 7 pair36 0 239 = true := by decide +kernel
private theorem row36_239 : suffix 7 pair36 239 = true := by decide +kernel

private theorem row36 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨1,0,3,3,0,0,0,0⟩ = true :=
  checked_row (stitch row36_0 (row36_239))

private def pair37 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,1,3,3,0,0,0,0⟩

private theorem row37_0 : suffix 7 pair37 0 = true := by decide +kernel

private theorem row37 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,1,3,3,0,0,0,0⟩ = true :=
  checked_row (row37_0)

private def pair38 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,0,4,3,0,0,0,0⟩

private theorem row38_0 : suffix 7 pair38 0 = true := by decide +kernel

private theorem row38 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,0,4,3,0,0,0,0⟩ = true :=
  checked_row (row38_0)

theorem batch7_12 :
    [⟨1,0,3,3,0,0,0,0⟩, ⟨0,1,3,3,0,0,0,0⟩, ⟨0,0,4,3,0,0,0,0⟩].all
      (scanOne sixth7 seventh7 7 (rapidOccupied 7)) = true := by
  simp only [List.all_cons, List.all_nil, row36, row37, row38, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
