module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 7, oriented free sections 25 through 27 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair24 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,1,4,2,0,0,0,0⟩

private theorem row24_0 : band 7 pair24 0 260 = true := by decide +kernel
private theorem row24_260 : suffix 7 pair24 260 = true := by decide +kernel

private theorem row24 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,1,4,2,0,0,0,0⟩ = true :=
  checked_row (stitch row24_0 (row24_260))

private def pair25 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,0,5,2,0,0,0,0⟩

private theorem row25_0 : suffix 7 pair25 0 = true := by decide +kernel

private theorem row25 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,0,5,2,0,0,0,0⟩ = true :=
  checked_row (row25_0)

private def pair26 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨2,2,0,3,0,0,0,0⟩

private theorem row26_0 : band 7 pair26 0 157 = true := by decide +kernel
private theorem row26_157 : band 7 pair26 157 18 = true := by decide +kernel
private theorem row26_175 : band 7 pair26 175 53 = true := by decide +kernel
private theorem row26_228 : suffix 7 pair26 228 = true := by decide +kernel

private theorem row26 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨2,2,0,3,0,0,0,0⟩ = true :=
  checked_row (stitch row26_0 (stitch row26_157 (stitch row26_175 (row26_228))))

theorem batch7_08 :
    [⟨0,1,4,2,0,0,0,0⟩, ⟨0,0,5,2,0,0,0,0⟩, ⟨2,2,0,3,0,0,0,0⟩].all
      (scanOne sixth7 seventh7 7 (rapidOccupied 7)) = true := by
  simp only [List.all_cons, List.all_nil, row24, row25, row26, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
