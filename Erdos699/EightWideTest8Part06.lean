module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 19 through 21 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair18 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,4,1,2,0,0,0,0⟩

private theorem row18_0 : suffix 8 pair18 0 = true := by decide +kernel

private theorem row18 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,4,1,2,0,0,0,0⟩ = true :=
  checked_eight (row18_0)

private def pair19 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,5,1,2,0,0,0,0⟩

private theorem row19_0 : band 8 pair19 0 377 = true := by decide +kernel
private theorem row19_377 : suffix 8 pair19 377 = true := by decide +kernel

private theorem row19 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,5,1,2,0,0,0,0⟩ = true :=
  checked_eight (stitch row19_0 (row19_377))

private def pair20 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨2,2,2,2,0,0,0,0⟩

private theorem row20_0 : band 8 pair20 0 136 = true := by decide +kernel
private theorem row20_136 : band 8 pair20 136 116 = true := by decide +kernel
private theorem row20_252 : band 8 pair20 252 49 = true := by decide +kernel
private theorem row20_301 : band 8 pair20 301 21 = true := by decide +kernel
private theorem row20_322 : band 8 pair20 322 13 = true := by decide +kernel
private theorem row20_335 : band 8 pair20 335 37 = true := by decide +kernel
private theorem row20_372 : suffix 8 pair20 372 = true := by decide +kernel

private theorem row20 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨2,2,2,2,0,0,0,0⟩ = true :=
  checked_eight (stitch row20_0 (stitch row20_136 (stitch row20_252 (stitch row20_301 (stitch row20_322 (stitch row20_335 (row20_372)))))))

theorem batch8_06 :
    [⟨1,4,1,2,0,0,0,0⟩, ⟨0,5,1,2,0,0,0,0⟩, ⟨2,2,2,2,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row18, row19, row20, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
