module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 7, oriented free sections 19 through 21 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair18 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨1,2,2,2,0,0,0,0⟩

private theorem row18_0 : band 7 pair18 0 173 = true := by decide +kernel
private theorem row18_173 : band 7 pair18 173 31 = true := by decide +kernel
private theorem row18_204 : band 7 pair18 204 24 = true := by decide +kernel
private theorem row18_228 : band 7 pair18 228 34 = true := by decide +kernel
private theorem row18_262 : suffix 7 pair18 262 = true := by decide +kernel

private theorem row18 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨1,2,2,2,0,0,0,0⟩ = true :=
  checked_row (stitch row18_0 (stitch row18_173 (stitch row18_204 (stitch row18_228 (row18_262)))))

private def pair19 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,3,2,2,0,0,0,0⟩

private theorem row19_0 : band 7 pair19 0 184 = true := by decide +kernel
private theorem row19_184 : band 7 pair19 184 47 = true := by decide +kernel
private theorem row19_231 : band 7 pair19 231 32 = true := by decide +kernel
private theorem row19_263 : suffix 7 pair19 263 = true := by decide +kernel

private theorem row19 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,3,2,2,0,0,0,0⟩ = true :=
  checked_row (stitch row19_0 (stitch row19_184 (stitch row19_231 (row19_263))))

private def pair20 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨2,0,3,2,0,0,0,0⟩

private theorem row20_0 : band 7 pair20 0 173 = true := by decide +kernel
private theorem row20_173 : band 7 pair20 173 37 = true := by decide +kernel
private theorem row20_210 : band 7 pair20 210 15 = true := by decide +kernel
private theorem row20_225 : suffix 7 pair20 225 = true := by decide +kernel

private theorem row20 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨2,0,3,2,0,0,0,0⟩ = true :=
  checked_row (stitch row20_0 (stitch row20_173 (stitch row20_210 (row20_225))))

theorem batch7_06 :
    [⟨1,2,2,2,0,0,0,0⟩, ⟨0,3,2,2,0,0,0,0⟩, ⟨2,0,3,2,0,0,0,0⟩].all
      (scanOne sixth7 seventh7 7 (rapidOccupied 7)) = true := by
  simp only [List.all_cons, List.all_nil, row18, row19, row20, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
