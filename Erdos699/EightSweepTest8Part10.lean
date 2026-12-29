module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 31 through 33 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair30 := pair sixth8 seventh8 8 ⟨0,1,5,2,0,0,0,0⟩

private theorem row30_0 : band 8 pair30 0 338 = true := by decide +kernel
private theorem row30_338 : band 8 pair30 338 37 = true := by decide +kernel
private theorem row30_375 : band 8 pair30 375 15 = true := by decide +kernel
private theorem row30_390 : band 8 pair30 390 6 = true := by decide +kernel
private theorem row30_396 : suffix 8 pair30 396 = true := by decide +kernel

private theorem row30 : firstRow sixth8 seventh8 8 ⟨0,1,5,2,0,0,0,0⟩ = true :=
  join (stitch row30_0 (stitch row30_338 (stitch row30_375 (stitch row30_390 (row30_396)))))

private def pair31 := pair sixth8 seventh8 8 ⟨0,0,6,2,0,0,0,0⟩

private theorem row31_0 : suffix 8 pair31 0 = true := by decide +kernel

private theorem row31 : firstRow sixth8 seventh8 8 ⟨0,0,6,2,0,0,0,0⟩ = true :=
  join (row31_0)

private def pair32 := pair sixth8 seventh8 8 ⟨2,3,0,3,0,0,0,0⟩

private theorem row32_0 : band 8 pair32 0 119 = true := by decide +kernel
private theorem row32_119 : band 8 pair32 119 2 = true := by decide +kernel
private theorem row32_121 : band 8 pair32 121 2 = true := by decide +kernel
private theorem row32_123 : band 8 pair32 123 11 = true := by decide +kernel
private theorem row32_134 : band 8 pair32 134 1 = true := by decide +kernel
private theorem row32_135 : band 8 pair32 135 1 = true := by decide +kernel
private theorem row32_136 : band 8 pair32 136 1 = true := by decide +kernel
private theorem row32_137 : band 8 pair32 137 79 = true := by decide +kernel
private theorem row32_216 : band 8 pair32 216 5 = true := by decide +kernel
private theorem row32_221 : band 8 pair32 221 14 = true := by decide +kernel
private theorem row32_235 : band 8 pair32 235 2 = true := by decide +kernel
private theorem row32_237 : band 8 pair32 237 1 = true := by decide +kernel
private theorem row32_238 : band 8 pair32 238 1 = true := by decide +kernel
private theorem row32_239 : band 8 pair32 239 1 = true := by decide +kernel
private theorem row32_240 : band 8 pair32 240 1 = true := by decide +kernel
private theorem row32_241 : band 8 pair32 241 8 = true := by decide +kernel
private theorem row32_249 : band 8 pair32 249 2 = true := by decide +kernel
private theorem row32_251 : band 8 pair32 251 1 = true := by decide +kernel
private theorem row32_252 : band 8 pair32 252 1 = true := by decide +kernel
private theorem row32_253 : band 8 pair32 253 3 = true := by decide +kernel
private theorem row32_256 : band 8 pair32 256 44 = true := by decide +kernel
private theorem row32_300 : band 8 pair32 300 4 = true := by decide +kernel
private theorem row32_304 : band 8 pair32 304 14 = true := by decide +kernel
private theorem row32_318 : band 8 pair32 318 1 = true := by decide +kernel
private theorem row32_319 : band 8 pair32 319 2 = true := by decide +kernel
private theorem row32_321 : band 8 pair32 321 1 = true := by decide +kernel
private theorem row32_322 : band 8 pair32 322 11 = true := by decide +kernel
private theorem row32_333 : band 8 pair32 333 43 = true := by decide +kernel
private theorem row32_376 : suffix 8 pair32 376 = true := by decide +kernel

private theorem row32 : firstRow sixth8 seventh8 8 ⟨2,3,0,3,0,0,0,0⟩ = true :=
  join (stitch row32_0 (stitch row32_119 (stitch row32_121 (stitch row32_123 (stitch row32_134 (stitch row32_135 (stitch row32_136 (stitch row32_137 (stitch row32_216 (stitch row32_221 (stitch row32_235 (stitch row32_237 (stitch row32_238 (stitch row32_239 (stitch row32_240 (stitch row32_241 (stitch row32_249 (stitch row32_251 (stitch row32_252 (stitch row32_253 (stitch row32_256 (stitch row32_300 (stitch row32_304 (stitch row32_318 (stitch row32_319 (stitch row32_321 (stitch row32_322 (stitch row32_333 (row32_376)))))))))))))))))))))))))))))

theorem batch8_10 :
    [⟨0,1,5,2,0,0,0,0⟩, ⟨0,0,6,2,0,0,0,0⟩, ⟨2,3,0,3,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row30, row31, row32, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
