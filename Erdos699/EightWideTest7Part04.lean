module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 7, oriented free sections 13 through 15 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair12 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,0,6,1,0,0,0,0⟩

private theorem row12_0 : suffix 7 pair12 0 = true := by decide +kernel

private theorem row12 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,0,6,1,0,0,0,0⟩ = true :=
  checked_row (row12_0)

private def pair13 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨1,4,0,2,0,0,0,0⟩

private theorem row13_0 : band 7 pair13 0 161 = true := by decide +kernel
private theorem row13_161 : band 7 pair13 161 20 = true := by decide +kernel
private theorem row13_181 : band 7 pair13 181 46 = true := by decide +kernel
private theorem row13_227 : suffix 7 pair13 227 = true := by decide +kernel

private theorem row13 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨1,4,0,2,0,0,0,0⟩ = true :=
  checked_row (stitch row13_0 (stitch row13_161 (stitch row13_181 (row13_227))))

private def pair14 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,5,0,2,0,0,0,0⟩

private theorem row14_0 : suffix 7 pair14 0 = true := by decide +kernel

private theorem row14 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,5,0,2,0,0,0,0⟩ = true :=
  checked_row (row14_0)

theorem batch7_04 :
    [⟨0,0,6,1,0,0,0,0⟩, ⟨1,4,0,2,0,0,0,0⟩, ⟨0,5,0,2,0,0,0,0⟩].all
      (scanOne sixth7 seventh7 7 (rapidOccupied 7)) = true := by
  simp only [List.all_cons, List.all_nil, row12, row13, row14, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
