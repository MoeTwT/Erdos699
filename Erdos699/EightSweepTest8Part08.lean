module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 25 through 27 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair24 := pair sixth8 seventh8 8 ⟨1,2,3,2,0,0,0,0⟩

private theorem row24_0 : band 8 pair24 0 137 = true := by decide +kernel
private theorem row24_137 : band 8 pair24 137 98 = true := by decide +kernel
private theorem row24_235 : band 8 pair24 235 4 = true := by decide +kernel
private theorem row24_239 : band 8 pair24 239 2 = true := by decide +kernel
private theorem row24_241 : band 8 pair24 241 9 = true := by decide +kernel
private theorem row24_250 : band 8 pair24 250 3 = true := by decide +kernel
private theorem row24_253 : band 8 pair24 253 1 = true := by decide +kernel
private theorem row24_254 : band 8 pair24 254 1 = true := by decide +kernel
private theorem row24_255 : band 8 pair24 255 1 = true := by decide +kernel
private theorem row24_256 : band 8 pair24 256 6 = true := by decide +kernel
private theorem row24_262 : band 8 pair24 262 3 = true := by decide +kernel
private theorem row24_265 : band 8 pair24 265 37 = true := by decide +kernel
private theorem row24_302 : band 8 pair24 302 2 = true := by decide +kernel
private theorem row24_304 : band 8 pair24 304 14 = true := by decide +kernel
private theorem row24_318 : band 8 pair24 318 1 = true := by decide +kernel
private theorem row24_319 : band 8 pair24 319 1 = true := by decide +kernel
private theorem row24_320 : band 8 pair24 320 2 = true := by decide +kernel
private theorem row24_322 : band 8 pair24 322 1 = true := by decide +kernel
private theorem row24_323 : band 8 pair24 323 1 = true := by decide +kernel
private theorem row24_324 : band 8 pair24 324 1 = true := by decide +kernel
private theorem row24_325 : band 8 pair24 325 7 = true := by decide +kernel
private theorem row24_332 : band 8 pair24 332 1 = true := by decide +kernel
private theorem row24_333 : band 8 pair24 333 1 = true := by decide +kernel
private theorem row24_334 : band 8 pair24 334 2 = true := by decide +kernel
private theorem row24_336 : band 8 pair24 336 1 = true := by decide +kernel
private theorem row24_337 : band 8 pair24 337 1 = true := by decide +kernel
private theorem row24_338 : band 8 pair24 338 7 = true := by decide +kernel
private theorem row24_345 : band 8 pair24 345 25 = true := by decide +kernel
private theorem row24_370 : band 8 pair24 370 4 = true := by decide +kernel
private theorem row24_374 : band 8 pair24 374 1 = true := by decide +kernel
private theorem row24_375 : band 8 pair24 375 2 = true := by decide +kernel
private theorem row24_377 : band 8 pair24 377 1 = true := by decide +kernel
private theorem row24_378 : band 8 pair24 378 1 = true := by decide +kernel
private theorem row24_379 : band 8 pair24 379 9 = true := by decide +kernel
private theorem row24_388 : band 8 pair24 388 1 = true := by decide +kernel
private theorem row24_389 : band 8 pair24 389 3 = true := by decide +kernel
private theorem row24_392 : suffix 8 pair24 392 = true := by decide +kernel

private theorem row24 : firstRow sixth8 seventh8 8 ⟨1,2,3,2,0,0,0,0⟩ = true :=
  join (stitch row24_0 (stitch row24_137 (stitch row24_235 (stitch row24_239 (stitch row24_241 (stitch row24_250 (stitch row24_253 (stitch row24_254 (stitch row24_255 (stitch row24_256 (stitch row24_262 (stitch row24_265 (stitch row24_302 (stitch row24_304 (stitch row24_318 (stitch row24_319 (stitch row24_320 (stitch row24_322 (stitch row24_323 (stitch row24_324 (stitch row24_325 (stitch row24_332 (stitch row24_333 (stitch row24_334 (stitch row24_336 (stitch row24_337 (stitch row24_338 (stitch row24_345 (stitch row24_370 (stitch row24_374 (stitch row24_375 (stitch row24_377 (stitch row24_378 (stitch row24_379 (stitch row24_388 (stitch row24_389 (row24_392)))))))))))))))))))))))))))))))))))))

private def pair25 := pair sixth8 seventh8 8 ⟨0,3,3,2,0,0,0,0⟩

private theorem row25_0 : band 8 pair25 0 239 = true := by decide +kernel
private theorem row25_239 : band 8 pair25 239 15 = true := by decide +kernel
private theorem row25_254 : band 8 pair25 254 8 = true := by decide +kernel
private theorem row25_262 : band 8 pair25 262 3 = true := by decide +kernel
private theorem row25_265 : band 8 pair25 265 49 = true := by decide +kernel
private theorem row25_314 : band 8 pair25 314 10 = true := by decide +kernel
private theorem row25_324 : band 8 pair25 324 9 = true := by decide +kernel
private theorem row25_333 : band 8 pair25 333 3 = true := by decide +kernel
private theorem row25_336 : band 8 pair25 336 1 = true := by decide +kernel
private theorem row25_337 : band 8 pair25 337 1 = true := by decide +kernel
private theorem row25_338 : band 8 pair25 338 1 = true := by decide +kernel
private theorem row25_339 : band 8 pair25 339 1 = true := by decide +kernel
private theorem row25_340 : band 8 pair25 340 6 = true := by decide +kernel
private theorem row25_346 : band 8 pair25 346 1 = true := by decide +kernel
private theorem row25_347 : band 8 pair25 347 28 = true := by decide +kernel
private theorem row25_375 : band 8 pair25 375 2 = true := by decide +kernel
private theorem row25_377 : band 8 pair25 377 1 = true := by decide +kernel
private theorem row25_378 : band 8 pair25 378 1 = true := by decide +kernel
private theorem row25_379 : band 8 pair25 379 9 = true := by decide +kernel
private theorem row25_388 : band 8 pair25 388 1 = true := by decide +kernel
private theorem row25_389 : band 8 pair25 389 1 = true := by decide +kernel
private theorem row25_390 : band 8 pair25 390 2 = true := by decide +kernel
private theorem row25_392 : band 8 pair25 392 1 = true := by decide +kernel
private theorem row25_393 : suffix 8 pair25 393 = true := by decide +kernel

private theorem row25 : firstRow sixth8 seventh8 8 ⟨0,3,3,2,0,0,0,0⟩ = true :=
  join (stitch row25_0 (stitch row25_239 (stitch row25_254 (stitch row25_262 (stitch row25_265 (stitch row25_314 (stitch row25_324 (stitch row25_333 (stitch row25_336 (stitch row25_337 (stitch row25_338 (stitch row25_339 (stitch row25_340 (stitch row25_346 (stitch row25_347 (stitch row25_375 (stitch row25_377 (stitch row25_378 (stitch row25_379 (stitch row25_388 (stitch row25_389 (stitch row25_390 (stitch row25_392 (row25_393))))))))))))))))))))))))

private def pair26 := pair sixth8 seventh8 8 ⟨2,0,4,2,0,0,0,0⟩

private theorem row26_0 : band 8 pair26 0 235 = true := by decide +kernel
private theorem row26_235 : band 8 pair26 235 6 = true := by decide +kernel
private theorem row26_241 : band 8 pair26 241 9 = true := by decide +kernel
private theorem row26_250 : band 8 pair26 250 3 = true := by decide +kernel
private theorem row26_253 : band 8 pair26 253 2 = true := by decide +kernel
private theorem row26_255 : band 8 pair26 255 43 = true := by decide +kernel
private theorem row26_298 : band 8 pair26 298 4 = true := by decide +kernel
private theorem row26_302 : band 8 pair26 302 2 = true := by decide +kernel
private theorem row26_304 : band 8 pair26 304 15 = true := by decide +kernel
private theorem row26_319 : band 8 pair26 319 1 = true := by decide +kernel
private theorem row26_320 : band 8 pair26 320 2 = true := by decide +kernel
private theorem row26_322 : band 8 pair26 322 1 = true := by decide +kernel
private theorem row26_323 : band 8 pair26 323 1 = true := by decide +kernel
private theorem row26_324 : band 8 pair26 324 9 = true := by decide +kernel
private theorem row26_333 : band 8 pair26 333 1 = true := by decide +kernel
private theorem row26_334 : band 8 pair26 334 3 = true := by decide +kernel
private theorem row26_337 : band 8 pair26 337 9 = true := by decide +kernel
private theorem row26_346 : band 8 pair26 346 28 = true := by decide +kernel
private theorem row26_374 : band 8 pair26 374 1 = true := by decide +kernel
private theorem row26_375 : band 8 pair26 375 3 = true := by decide +kernel
private theorem row26_378 : band 8 pair26 378 11 = true := by decide +kernel
private theorem row26_389 : suffix 8 pair26 389 = true := by decide +kernel

private theorem row26 : firstRow sixth8 seventh8 8 ⟨2,0,4,2,0,0,0,0⟩ = true :=
  join (stitch row26_0 (stitch row26_235 (stitch row26_241 (stitch row26_250 (stitch row26_253 (stitch row26_255 (stitch row26_298 (stitch row26_302 (stitch row26_304 (stitch row26_319 (stitch row26_320 (stitch row26_322 (stitch row26_323 (stitch row26_324 (stitch row26_333 (stitch row26_334 (stitch row26_337 (stitch row26_346 (stitch row26_374 (stitch row26_375 (stitch row26_378 (row26_389))))))))))))))))))))))

theorem batch8_08 :
    [⟨1,2,3,2,0,0,0,0⟩, ⟨0,3,3,2,0,0,0,0⟩, ⟨2,0,4,2,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row24, row25, row26, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
