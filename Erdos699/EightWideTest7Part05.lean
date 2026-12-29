module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 7, oriented free sections 16 through 18 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair15 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨1,3,1,2,0,0,0,0⟩

private theorem row15_0 : band 7 pair15 0 102 = true := by decide +kernel
private theorem row15_102 : band 7 pair15 102 78 = true := by decide +kernel
private theorem row15_180 : band 7 pair15 180 35 = true := by decide +kernel
private theorem row15_215 : band 7 pair15 215 43 = true := by decide +kernel
private theorem row15_258 : suffix 7 pair15 258 = true := by decide +kernel

private theorem row15 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨1,3,1,2,0,0,0,0⟩ = true :=
  checked_row (stitch row15_0 (stitch row15_102 (stitch row15_180 (stitch row15_215 (row15_258)))))

private def pair16 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,4,1,2,0,0,0,0⟩

private theorem row16_0 : band 7 pair16 0 184 = true := by decide +kernel
private theorem row16_184 : band 7 pair16 184 52 = true := by decide +kernel
private theorem row16_236 : suffix 7 pair16 236 = true := by decide +kernel

private theorem row16 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,4,1,2,0,0,0,0⟩ = true :=
  checked_row (stitch row16_0 (stitch row16_184 (row16_236)))

private def pair17 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨2,1,2,2,0,0,0,0⟩

private theorem row17_0 : band 7 pair17 0 140 = true := by decide +kernel
private theorem row17_140 : band 7 pair17 140 34 = true := by decide +kernel
private theorem row17_174 : band 7 pair17 174 39 = true := by decide +kernel
private theorem row17_213 : band 7 pair17 213 14 = true := by decide +kernel
private theorem row17_227 : suffix 7 pair17 227 = true := by decide +kernel

private theorem row17 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨2,1,2,2,0,0,0,0⟩ = true :=
  checked_row (stitch row17_0 (stitch row17_140 (stitch row17_174 (stitch row17_213 (row17_227)))))

theorem batch7_05 :
    [⟨1,3,1,2,0,0,0,0⟩, ⟨0,4,1,2,0,0,0,0⟩, ⟨2,1,2,2,0,0,0,0⟩].all
      (scanOne sixth7 seventh7 7 (rapidOccupied 7)) = true := by
  simp only [List.all_cons, List.all_nil, row15, row16, row17, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
