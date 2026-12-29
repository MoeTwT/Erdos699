module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 37 through 39 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair36 := pair sixth8 seventh8 8 ⟨2,2,1,3,0,0,0,0⟩

private theorem row36_0 : band 8 pair36 0 122 = true := by decide +kernel
private theorem row36_122 : band 8 pair36 122 9 = true := by decide +kernel
private theorem row36_131 : band 8 pair36 131 3 = true := by decide +kernel
private theorem row36_134 : band 8 pair36 134 1 = true := by decide +kernel
private theorem row36_135 : band 8 pair36 135 1 = true := by decide +kernel
private theorem row36_136 : band 8 pair36 136 1 = true := by decide +kernel
private theorem row36_137 : band 8 pair36 137 6 = true := by decide +kernel
private theorem row36_143 : band 8 pair36 143 75 = true := by decide +kernel
private theorem row36_218 : band 8 pair36 218 16 = true := by decide +kernel
private theorem row36_234 : band 8 pair36 234 4 = true := by decide +kernel
private theorem row36_238 : band 8 pair36 238 1 = true := by decide +kernel
private theorem row36_239 : band 8 pair36 239 1 = true := by decide +kernel
private theorem row36_240 : band 8 pair36 240 1 = true := by decide +kernel
private theorem row36_241 : band 8 pair36 241 7 = true := by decide +kernel
private theorem row36_248 : band 8 pair36 248 2 = true := by decide +kernel
private theorem row36_250 : band 8 pair36 250 2 = true := by decide +kernel
private theorem row36_252 : band 8 pair36 252 1 = true := by decide +kernel
private theorem row36_253 : band 8 pair36 253 1 = true := by decide +kernel
private theorem row36_254 : band 8 pair36 254 1 = true := by decide +kernel
private theorem row36_255 : band 8 pair36 255 1 = true := by decide +kernel
private theorem row36_256 : band 8 pair36 256 40 = true := by decide +kernel
private theorem row36_296 : band 8 pair36 296 5 = true := by decide +kernel
private theorem row36_301 : band 8 pair36 301 1 = true := by decide +kernel
private theorem row36_302 : band 8 pair36 302 2 = true := by decide +kernel
private theorem row36_304 : band 8 pair36 304 14 = true := by decide +kernel
private theorem row36_318 : band 8 pair36 318 1 = true := by decide +kernel
private theorem row36_319 : band 8 pair36 319 1 = true := by decide +kernel
private theorem row36_320 : band 8 pair36 320 2 = true := by decide +kernel
private theorem row36_322 : band 8 pair36 322 1 = true := by decide +kernel
private theorem row36_323 : band 8 pair36 323 9 = true := by decide +kernel
private theorem row36_332 : band 8 pair36 332 1 = true := by decide +kernel
private theorem row36_333 : band 8 pair36 333 2 = true := by decide +kernel
private theorem row36_335 : band 8 pair36 335 11 = true := by decide +kernel
private theorem row36_346 : band 8 pair36 346 41 = true := by decide +kernel
private theorem row36_387 : suffix 8 pair36 387 = true := by decide +kernel

private theorem row36 : firstRow sixth8 seventh8 8 ⟨2,2,1,3,0,0,0,0⟩ = true :=
  join (stitch row36_0 (stitch row36_122 (stitch row36_131 (stitch row36_134 (stitch row36_135 (stitch row36_136 (stitch row36_137 (stitch row36_143 (stitch row36_218 (stitch row36_234 (stitch row36_238 (stitch row36_239 (stitch row36_240 (stitch row36_241 (stitch row36_248 (stitch row36_250 (stitch row36_252 (stitch row36_253 (stitch row36_254 (stitch row36_255 (stitch row36_256 (stitch row36_296 (stitch row36_301 (stitch row36_302 (stitch row36_304 (stitch row36_318 (stitch row36_319 (stitch row36_320 (stitch row36_322 (stitch row36_323 (stitch row36_332 (stitch row36_333 (stitch row36_335 (stitch row36_346 (row36_387)))))))))))))))))))))))))))))))))))

private def pair37 := pair sixth8 seventh8 8 ⟨1,3,1,3,0,0,0,0⟩

private theorem row37_0 : band 8 pair37 0 134 = true := by decide +kernel
private theorem row37_134 : band 8 pair37 134 3 = true := by decide +kernel
private theorem row37_137 : band 8 pair37 137 9 = true := by decide +kernel
private theorem row37_146 : band 8 pair37 146 76 = true := by decide +kernel
private theorem row37_222 : band 8 pair37 222 17 = true := by decide +kernel
private theorem row37_239 : band 8 pair37 239 2 = true := by decide +kernel
private theorem row37_241 : band 8 pair37 241 1 = true := by decide +kernel
private theorem row37_242 : band 8 pair37 242 8 = true := by decide +kernel
private theorem row37_250 : band 8 pair37 250 3 = true := by decide +kernel
private theorem row37_253 : band 8 pair37 253 1 = true := by decide +kernel
private theorem row37_254 : band 8 pair37 254 1 = true := by decide +kernel
private theorem row37_255 : band 8 pair37 255 1 = true := by decide +kernel
private theorem row37_256 : band 8 pair37 256 5 = true := by decide +kernel
private theorem row37_261 : band 8 pair37 261 1 = true := by decide +kernel
private theorem row37_262 : band 8 pair37 262 1 = true := by decide +kernel
private theorem row37_263 : band 8 pair37 263 34 = true := by decide +kernel
private theorem row37_297 : band 8 pair37 297 21 = true := by decide +kernel
private theorem row37_318 : band 8 pair37 318 4 = true := by decide +kernel
private theorem row37_322 : band 8 pair37 322 1 = true := by decide +kernel
private theorem row37_323 : band 8 pair37 323 1 = true := by decide +kernel
private theorem row37_324 : band 8 pair37 324 1 = true := by decide +kernel
private theorem row37_325 : band 8 pair37 325 8 = true := by decide +kernel
private theorem row37_333 : band 8 pair37 333 1 = true := by decide +kernel
private theorem row37_334 : band 8 pair37 334 2 = true := by decide +kernel
private theorem row37_336 : band 8 pair37 336 1 = true := by decide +kernel
private theorem row37_337 : band 8 pair37 337 2 = true := by decide +kernel
private theorem row37_339 : band 8 pair37 339 7 = true := by decide +kernel
private theorem row37_346 : band 8 pair37 346 29 = true := by decide +kernel
private theorem row37_375 : band 8 pair37 375 14 = true := by decide +kernel
private theorem row37_389 : suffix 8 pair37 389 = true := by decide +kernel

private theorem row37 : firstRow sixth8 seventh8 8 ⟨1,3,1,3,0,0,0,0⟩ = true :=
  join (stitch row37_0 (stitch row37_134 (stitch row37_137 (stitch row37_146 (stitch row37_222 (stitch row37_239 (stitch row37_241 (stitch row37_242 (stitch row37_250 (stitch row37_253 (stitch row37_254 (stitch row37_255 (stitch row37_256 (stitch row37_261 (stitch row37_262 (stitch row37_263 (stitch row37_297 (stitch row37_318 (stitch row37_322 (stitch row37_323 (stitch row37_324 (stitch row37_325 (stitch row37_333 (stitch row37_334 (stitch row37_336 (stitch row37_337 (stitch row37_339 (stitch row37_346 (stitch row37_375 (row37_389))))))))))))))))))))))))))))))

private def pair38 := pair sixth8 seventh8 8 ⟨0,4,1,3,0,0,0,0⟩

private theorem row38_0 : band 8 pair38 0 251 = true := by decide +kernel
private theorem row38_251 : band 8 pair38 251 5 = true := by decide +kernel
private theorem row38_256 : band 8 pair38 256 10 = true := by decide +kernel
private theorem row38_266 : band 8 pair38 266 57 = true := by decide +kernel
private theorem row38_323 : band 8 pair38 323 11 = true := by decide +kernel
private theorem row38_334 : band 8 pair38 334 3 = true := by decide +kernel
private theorem row38_337 : band 8 pair38 337 1 = true := by decide +kernel
private theorem row38_338 : band 8 pair38 338 8 = true := by decide +kernel
private theorem row38_346 : band 8 pair38 346 31 = true := by decide +kernel
private theorem row38_377 : band 8 pair38 377 15 = true := by decide +kernel
private theorem row38_392 : suffix 8 pair38 392 = true := by decide +kernel

private theorem row38 : firstRow sixth8 seventh8 8 ⟨0,4,1,3,0,0,0,0⟩ = true :=
  join (stitch row38_0 (stitch row38_251 (stitch row38_256 (stitch row38_266 (stitch row38_323 (stitch row38_334 (stitch row38_337 (stitch row38_338 (stitch row38_346 (stitch row38_377 (row38_392)))))))))))

theorem batch8_12 :
    [⟨2,2,1,3,0,0,0,0⟩, ⟨1,3,1,3,0,0,0,0⟩, ⟨0,4,1,3,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row36, row37, row38, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
