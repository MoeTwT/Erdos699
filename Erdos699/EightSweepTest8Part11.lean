module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 34 through 36 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair33 := pair sixth8 seventh8 8 ⟨1,4,0,3,0,0,0,0⟩

private theorem row33_0 : band 8 pair33 0 136 = true := by decide +kernel
private theorem row33_136 : band 8 pair33 136 98 = true := by decide +kernel
private theorem row33_234 : band 8 pair33 234 5 = true := by decide +kernel
private theorem row33_239 : band 8 pair33 239 2 = true := by decide +kernel
private theorem row33_241 : band 8 pair33 241 9 = true := by decide +kernel
private theorem row33_250 : band 8 pair33 250 2 = true := by decide +kernel
private theorem row33_252 : band 8 pair33 252 1 = true := by decide +kernel
private theorem row33_253 : band 8 pair33 253 1 = true := by decide +kernel
private theorem row33_254 : band 8 pair33 254 3 = true := by decide +kernel
private theorem row33_257 : band 8 pair33 257 7 = true := by decide +kernel
private theorem row33_264 : band 8 pair33 264 54 = true := by decide +kernel
private theorem row33_318 : band 8 pair33 318 3 = true := by decide +kernel
private theorem row33_321 : band 8 pair33 321 1 = true := by decide +kernel
private theorem row33_322 : band 8 pair33 322 2 = true := by decide +kernel
private theorem row33_324 : band 8 pair33 324 8 = true := by decide +kernel
private theorem row33_332 : band 8 pair33 332 4 = true := by decide +kernel
private theorem row33_336 : band 8 pair33 336 1 = true := by decide +kernel
private theorem row33_337 : band 8 pair33 337 50 = true := by decide +kernel
private theorem row33_387 : suffix 8 pair33 387 = true := by decide +kernel

private theorem row33 : firstRow sixth8 seventh8 8 ⟨1,4,0,3,0,0,0,0⟩ = true :=
  join (stitch row33_0 (stitch row33_136 (stitch row33_234 (stitch row33_239 (stitch row33_241 (stitch row33_250 (stitch row33_252 (stitch row33_253 (stitch row33_254 (stitch row33_257 (stitch row33_264 (stitch row33_318 (stitch row33_321 (stitch row33_322 (stitch row33_324 (stitch row33_332 (stitch row33_336 (stitch row33_337 (row33_387)))))))))))))))))))

private def pair34 := pair sixth8 seventh8 8 ⟨0,5,0,3,0,0,0,0⟩

private theorem row34_0 : band 8 pair34 0 253 = true := by decide +kernel
private theorem row34_253 : band 8 pair34 253 11 = true := by decide +kernel
private theorem row34_264 : band 8 pair34 264 72 = true := by decide +kernel
private theorem row34_336 : band 8 pair34 336 32 = true := by decide +kernel
private theorem row34_368 : suffix 8 pair34 368 = true := by decide +kernel

private theorem row34 : firstRow sixth8 seventh8 8 ⟨0,5,0,3,0,0,0,0⟩ = true :=
  join (stitch row34_0 (stitch row34_253 (stitch row34_264 (stitch row34_336 (row34_368)))))

private def pair35 := pair sixth8 seventh8 8 ⟨3,1,1,3,0,0,0,0⟩

private theorem row35_0 : band 8 pair35 0 116 = true := by decide +kernel
private theorem row35_116 : band 8 pair35 116 4 = true := by decide +kernel
private theorem row35_120 : band 8 pair35 120 1 = true := by decide +kernel
private theorem row35_121 : band 8 pair35 121 1 = true := by decide +kernel
private theorem row35_122 : band 8 pair35 122 1 = true := by decide +kernel
private theorem row35_123 : band 8 pair35 123 11 = true := by decide +kernel
private theorem row35_134 : band 8 pair35 134 1 = true := by decide +kernel
private theorem row35_135 : band 8 pair35 135 9 = true := by decide +kernel
private theorem row35_144 : band 8 pair35 144 73 = true := by decide +kernel
private theorem row35_217 : band 8 pair35 217 1 = true := by decide +kernel
private theorem row35_218 : band 8 pair35 218 2 = true := by decide +kernel
private theorem row35_220 : band 8 pair35 220 13 = true := by decide +kernel
private theorem row35_233 : band 8 pair35 233 2 = true := by decide +kernel
private theorem row35_235 : band 8 pair35 235 2 = true := by decide +kernel
private theorem row35_237 : band 8 pair35 237 1 = true := by decide +kernel
private theorem row35_238 : band 8 pair35 238 1 = true := by decide +kernel
private theorem row35_239 : band 8 pair35 239 1 = true := by decide +kernel
private theorem row35_240 : band 8 pair35 240 1 = true := by decide +kernel
private theorem row35_241 : band 8 pair35 241 8 = true := by decide +kernel
private theorem row35_249 : band 8 pair35 249 1 = true := by decide +kernel
private theorem row35_250 : band 8 pair35 250 3 = true := by decide +kernel
private theorem row35_253 : band 8 pair35 253 18 = true := by decide +kernel
private theorem row35_271 : band 8 pair35 271 30 = true := by decide +kernel
private theorem row35_301 : band 8 pair35 301 2 = true := by decide +kernel
private theorem row35_303 : band 8 pair35 303 15 = true := by decide +kernel
private theorem row35_318 : band 8 pair35 318 3 = true := by decide +kernel
private theorem row35_321 : band 8 pair35 321 12 = true := by decide +kernel
private theorem row35_333 : suffix 8 pair35 333 = true := by decide +kernel

private theorem row35 : firstRow sixth8 seventh8 8 ⟨3,1,1,3,0,0,0,0⟩ = true :=
  join (stitch row35_0 (stitch row35_116 (stitch row35_120 (stitch row35_121 (stitch row35_122 (stitch row35_123 (stitch row35_134 (stitch row35_135 (stitch row35_144 (stitch row35_217 (stitch row35_218 (stitch row35_220 (stitch row35_233 (stitch row35_235 (stitch row35_237 (stitch row35_238 (stitch row35_239 (stitch row35_240 (stitch row35_241 (stitch row35_249 (stitch row35_250 (stitch row35_253 (stitch row35_271 (stitch row35_301 (stitch row35_303 (stitch row35_318 (stitch row35_321 (row35_333))))))))))))))))))))))))))))

theorem batch8_11 :
    [⟨1,4,0,3,0,0,0,0⟩, ⟨0,5,0,3,0,0,0,0⟩, ⟨3,1,1,3,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row33, row34, row35, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
