module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 16 through 18 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair15 := pair sixth8 seventh8 8 ⟨0,0,7,1,0,0,0,0⟩

private theorem row15_0 : suffix 8 pair15 0 = true := by decide +kernel

private theorem row15 : firstRow sixth8 seventh8 8 ⟨0,0,7,1,0,0,0,0⟩ = true :=
  join (row15_0)

private def pair16 := pair sixth8 seventh8 8 ⟨1,5,0,2,0,0,0,0⟩

private theorem row16_0 : band 8 pair16 0 133 = true := by decide +kernel
private theorem row16_133 : band 8 pair16 133 3 = true := by decide +kernel
private theorem row16_136 : band 8 pair16 136 80 = true := by decide +kernel
private theorem row16_216 : band 8 pair16 216 21 = true := by decide +kernel
private theorem row16_237 : band 8 pair16 237 1 = true := by decide +kernel
private theorem row16_238 : band 8 pair16 238 10 = true := by decide +kernel
private theorem row16_248 : band 8 pair16 248 3 = true := by decide +kernel
private theorem row16_251 : band 8 pair16 251 1 = true := by decide +kernel
private theorem row16_252 : band 8 pair16 252 1 = true := by decide +kernel
private theorem row16_253 : band 8 pair16 253 47 = true := by decide +kernel
private theorem row16_300 : band 8 pair16 300 20 = true := by decide +kernel
private theorem row16_320 : band 8 pair16 320 11 = true := by decide +kernel
private theorem row16_331 : band 8 pair16 331 4 = true := by decide +kernel
private theorem row16_335 : band 8 pair16 335 54 = true := by decide +kernel
private theorem row16_389 : suffix 8 pair16 389 = true := by decide +kernel

private theorem row16 : firstRow sixth8 seventh8 8 ⟨1,5,0,2,0,0,0,0⟩ = true :=
  join (stitch row16_0 (stitch row16_133 (stitch row16_136 (stitch row16_216 (stitch row16_237 (stitch row16_238 (stitch row16_248 (stitch row16_251 (stitch row16_252 (stitch row16_253 (stitch row16_300 (stitch row16_320 (stitch row16_331 (stitch row16_335 (row16_389)))))))))))))))

private def pair17 := pair sixth8 seventh8 8 ⟨0,6,0,2,0,0,0,0⟩

private theorem row17_0 : band 8 pair17 0 254 = true := by decide +kernel
private theorem row17_254 : band 8 pair17 254 81 = true := by decide +kernel
private theorem row17_335 : band 8 pair17 335 95 = true := by decide +kernel
private theorem row17_430 : suffix 8 pair17 430 = true := by decide +kernel

private theorem row17 : firstRow sixth8 seventh8 8 ⟨0,6,0,2,0,0,0,0⟩ = true :=
  join (stitch row17_0 (stitch row17_254 (stitch row17_335 (row17_430))))

theorem batch8_05 :
    [⟨0,0,7,1,0,0,0,0⟩, ⟨1,5,0,2,0,0,0,0⟩, ⟨0,6,0,2,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row15, row16, row17, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
