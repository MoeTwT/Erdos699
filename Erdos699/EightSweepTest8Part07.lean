module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 22 through 24 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair21 := pair sixth8 seventh8 8 ⟨1,3,2,2,0,0,0,0⟩

private theorem row21_0 : band 8 pair21 0 133 = true := by decide +kernel
private theorem row21_133 : band 8 pair21 133 3 = true := by decide +kernel
private theorem row21_136 : band 8 pair21 136 1 = true := by decide +kernel
private theorem row21_137 : band 8 pair21 137 52 = true := by decide +kernel
private theorem row21_189 : band 8 pair21 189 48 = true := by decide +kernel
private theorem row21_237 : band 8 pair21 237 2 = true := by decide +kernel
private theorem row21_239 : band 8 pair21 239 1 = true := by decide +kernel
private theorem row21_240 : band 8 pair21 240 2 = true := by decide +kernel
private theorem row21_242 : band 8 pair21 242 7 = true := by decide +kernel
private theorem row21_249 : band 8 pair21 249 1 = true := by decide +kernel
private theorem row21_250 : band 8 pair21 250 2 = true := by decide +kernel
private theorem row21_252 : band 8 pair21 252 1 = true := by decide +kernel
private theorem row21_253 : band 8 pair21 253 1 = true := by decide +kernel
private theorem row21_254 : band 8 pair21 254 1 = true := by decide +kernel
private theorem row21_255 : band 8 pair21 255 1 = true := by decide +kernel
private theorem row21_256 : band 8 pair21 256 6 = true := by decide +kernel
private theorem row21_262 : band 8 pair21 262 1 = true := by decide +kernel
private theorem row21_263 : band 8 pair21 263 38 = true := by decide +kernel
private theorem row21_301 : band 8 pair21 301 1 = true := by decide +kernel
private theorem row21_302 : band 8 pair21 302 12 = true := by decide +kernel
private theorem row21_314 : band 8 pair21 314 4 = true := by decide +kernel
private theorem row21_318 : band 8 pair21 318 1 = true := by decide +kernel
private theorem row21_319 : band 8 pair21 319 2 = true := by decide +kernel
private theorem row21_321 : band 8 pair21 321 1 = true := by decide +kernel
private theorem row21_322 : band 8 pair21 322 1 = true := by decide +kernel
private theorem row21_323 : band 8 pair21 323 1 = true := by decide +kernel
private theorem row21_324 : band 8 pair21 324 1 = true := by decide +kernel
private theorem row21_325 : band 8 pair21 325 7 = true := by decide +kernel
private theorem row21_332 : band 8 pair21 332 1 = true := by decide +kernel
private theorem row21_333 : band 8 pair21 333 1 = true := by decide +kernel
private theorem row21_334 : band 8 pair21 334 2 = true := by decide +kernel
private theorem row21_336 : band 8 pair21 336 1 = true := by decide +kernel
private theorem row21_337 : band 8 pair21 337 10 = true := by decide +kernel
private theorem row21_347 : band 8 pair21 347 26 = true := by decide +kernel
private theorem row21_373 : band 8 pair21 373 1 = true := by decide +kernel
private theorem row21_374 : band 8 pair21 374 1 = true := by decide +kernel
private theorem row21_375 : band 8 pair21 375 2 = true := by decide +kernel
private theorem row21_377 : band 8 pair21 377 1 = true := by decide +kernel
private theorem row21_378 : band 8 pair21 378 10 = true := by decide +kernel
private theorem row21_388 : band 8 pair21 388 3 = true := by decide +kernel
private theorem row21_391 : suffix 8 pair21 391 = true := by decide +kernel

private theorem row21 : firstRow sixth8 seventh8 8 ⟨1,3,2,2,0,0,0,0⟩ = true :=
  join (stitch row21_0 (stitch row21_133 (stitch row21_136 (stitch row21_137 (stitch row21_189 (stitch row21_237 (stitch row21_239 (stitch row21_240 (stitch row21_242 (stitch row21_249 (stitch row21_250 (stitch row21_252 (stitch row21_253 (stitch row21_254 (stitch row21_255 (stitch row21_256 (stitch row21_262 (stitch row21_263 (stitch row21_301 (stitch row21_302 (stitch row21_314 (stitch row21_318 (stitch row21_319 (stitch row21_321 (stitch row21_322 (stitch row21_323 (stitch row21_324 (stitch row21_325 (stitch row21_332 (stitch row21_333 (stitch row21_334 (stitch row21_336 (stitch row21_337 (stitch row21_347 (stitch row21_373 (stitch row21_374 (stitch row21_375 (stitch row21_377 (stitch row21_378 (stitch row21_388 (row21_391)))))))))))))))))))))))))))))))))))))))))

private def pair22 := pair sixth8 seventh8 8 ⟨0,4,2,2,0,0,0,0⟩

private theorem row22_0 : band 8 pair22 0 148 = true := by decide +kernel
private theorem row22_148 : band 8 pair22 148 93 = true := by decide +kernel
private theorem row22_241 : band 8 pair22 241 11 = true := by decide +kernel
private theorem row22_252 : band 8 pair22 252 1 = true := by decide +kernel
private theorem row22_253 : band 8 pair22 253 1 = true := by decide +kernel
private theorem row22_254 : band 8 pair22 254 1 = true := by decide +kernel
private theorem row22_255 : band 8 pair22 255 1 = true := by decide +kernel
private theorem row22_256 : band 8 pair22 256 6 = true := by decide +kernel
private theorem row22_262 : band 8 pair22 262 1 = true := by decide +kernel
private theorem row22_263 : band 8 pair22 263 42 = true := by decide +kernel
private theorem row22_305 : band 8 pair22 305 17 = true := by decide +kernel
private theorem row22_322 : band 8 pair22 322 2 = true := by decide +kernel
private theorem row22_324 : band 8 pair22 324 1 = true := by decide +kernel
private theorem row22_325 : band 8 pair22 325 8 = true := by decide +kernel
private theorem row22_333 : band 8 pair22 333 2 = true := by decide +kernel
private theorem row22_335 : band 8 pair22 335 1 = true := by decide +kernel
private theorem row22_336 : band 8 pair22 336 1 = true := by decide +kernel
private theorem row22_337 : band 8 pair22 337 2 = true := by decide +kernel
private theorem row22_339 : band 8 pair22 339 6 = true := by decide +kernel
private theorem row22_345 : band 8 pair22 345 1 = true := by decide +kernel
private theorem row22_346 : band 8 pair22 346 28 = true := by decide +kernel
private theorem row22_374 : band 8 pair22 374 4 = true := by decide +kernel
private theorem row22_378 : band 8 pair22 378 10 = true := by decide +kernel
private theorem row22_388 : band 8 pair22 388 2 = true := by decide +kernel
private theorem row22_390 : band 8 pair22 390 2 = true := by decide +kernel
private theorem row22_392 : suffix 8 pair22 392 = true := by decide +kernel

private theorem row22 : firstRow sixth8 seventh8 8 ⟨0,4,2,2,0,0,0,0⟩ = true :=
  join (stitch row22_0 (stitch row22_148 (stitch row22_241 (stitch row22_252 (stitch row22_253 (stitch row22_254 (stitch row22_255 (stitch row22_256 (stitch row22_262 (stitch row22_263 (stitch row22_305 (stitch row22_322 (stitch row22_324 (stitch row22_325 (stitch row22_333 (stitch row22_335 (stitch row22_336 (stitch row22_337 (stitch row22_339 (stitch row22_345 (stitch row22_346 (stitch row22_374 (stitch row22_378 (stitch row22_388 (stitch row22_390 (row22_392))))))))))))))))))))))))))

private def pair23 := pair sixth8 seventh8 8 ⟨2,1,3,2,0,0,0,0⟩

private theorem row23_0 : band 8 pair23 0 123 = true := by decide +kernel
private theorem row23_123 : band 8 pair23 123 11 = true := by decide +kernel
private theorem row23_134 : band 8 pair23 134 1 = true := by decide +kernel
private theorem row23_135 : band 8 pair23 135 9 = true := by decide +kernel
private theorem row23_144 : band 8 pair23 144 77 = true := by decide +kernel
private theorem row23_221 : band 8 pair23 221 14 = true := by decide +kernel
private theorem row23_235 : band 8 pair23 235 3 = true := by decide +kernel
private theorem row23_238 : band 8 pair23 238 1 = true := by decide +kernel
private theorem row23_239 : band 8 pair23 239 1 = true := by decide +kernel
private theorem row23_240 : band 8 pair23 240 1 = true := by decide +kernel
private theorem row23_241 : band 8 pair23 241 1 = true := by decide +kernel
private theorem row23_242 : band 8 pair23 242 7 = true := by decide +kernel
private theorem row23_249 : band 8 pair23 249 1 = true := by decide +kernel
private theorem row23_250 : band 8 pair23 250 2 = true := by decide +kernel
private theorem row23_252 : band 8 pair23 252 1 = true := by decide +kernel
private theorem row23_253 : band 8 pair23 253 1 = true := by decide +kernel
private theorem row23_254 : band 8 pair23 254 1 = true := by decide +kernel
private theorem row23_255 : band 8 pair23 255 1 = true := by decide +kernel
private theorem row23_256 : band 8 pair23 256 15 = true := by decide +kernel
private theorem row23_271 : band 8 pair23 271 29 = true := by decide +kernel
private theorem row23_300 : band 8 pair23 300 2 = true := by decide +kernel
private theorem row23_302 : band 8 pair23 302 2 = true := by decide +kernel
private theorem row23_304 : band 8 pair23 304 10 = true := by decide +kernel
private theorem row23_314 : band 8 pair23 314 4 = true := by decide +kernel
private theorem row23_318 : band 8 pair23 318 1 = true := by decide +kernel
private theorem row23_319 : band 8 pair23 319 1 = true := by decide +kernel
private theorem row23_320 : band 8 pair23 320 1 = true := by decide +kernel
private theorem row23_321 : band 8 pair23 321 1 = true := by decide +kernel
private theorem row23_322 : band 8 pair23 322 1 = true := by decide +kernel
private theorem row23_323 : band 8 pair23 323 1 = true := by decide +kernel
private theorem row23_324 : band 8 pair23 324 1 = true := by decide +kernel
private theorem row23_325 : band 8 pair23 325 7 = true := by decide +kernel
private theorem row23_332 : band 8 pair23 332 1 = true := by decide +kernel
private theorem row23_333 : band 8 pair23 333 1 = true := by decide +kernel
private theorem row23_334 : band 8 pair23 334 2 = true := by decide +kernel
private theorem row23_336 : band 8 pair23 336 1 = true := by decide +kernel
private theorem row23_337 : band 8 pair23 337 32 = true := by decide +kernel
private theorem row23_369 : band 8 pair23 369 4 = true := by decide +kernel
private theorem row23_373 : band 8 pair23 373 1 = true := by decide +kernel
private theorem row23_374 : band 8 pair23 374 1 = true := by decide +kernel
private theorem row23_375 : band 8 pair23 375 11 = true := by decide +kernel
private theorem row23_386 : suffix 8 pair23 386 = true := by decide +kernel

private theorem row23 : firstRow sixth8 seventh8 8 ⟨2,1,3,2,0,0,0,0⟩ = true :=
  join (stitch row23_0 (stitch row23_123 (stitch row23_134 (stitch row23_135 (stitch row23_144 (stitch row23_221 (stitch row23_235 (stitch row23_238 (stitch row23_239 (stitch row23_240 (stitch row23_241 (stitch row23_242 (stitch row23_249 (stitch row23_250 (stitch row23_252 (stitch row23_253 (stitch row23_254 (stitch row23_255 (stitch row23_256 (stitch row23_271 (stitch row23_300 (stitch row23_302 (stitch row23_304 (stitch row23_314 (stitch row23_318 (stitch row23_319 (stitch row23_320 (stitch row23_321 (stitch row23_322 (stitch row23_323 (stitch row23_324 (stitch row23_325 (stitch row23_332 (stitch row23_333 (stitch row23_334 (stitch row23_336 (stitch row23_337 (stitch row23_369 (stitch row23_373 (stitch row23_374 (stitch row23_375 (row23_386))))))))))))))))))))))))))))))))))))))))))

theorem batch8_07 :
    [⟨1,3,2,2,0,0,0,0⟩, ⟨0,4,2,2,0,0,0,0⟩, ⟨2,1,3,2,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row21, row22, row23, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
