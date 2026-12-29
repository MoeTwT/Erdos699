module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 28 through 30 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair27 := pair sixth8 seventh8 8 ⟨1,1,4,2,0,0,0,0⟩

private theorem row27_0 : band 8 pair27 0 241 = true := by decide +kernel
private theorem row27_241 : band 8 pair27 241 12 = true := by decide +kernel
private theorem row27_253 : band 8 pair27 253 1 = true := by decide +kernel
private theorem row27_254 : band 8 pair27 254 2 = true := by decide +kernel
private theorem row27_256 : band 8 pair27 256 9 = true := by decide +kernel
private theorem row27_265 : band 8 pair27 265 54 = true := by decide +kernel
private theorem row27_319 : band 8 pair27 319 3 = true := by decide +kernel
private theorem row27_322 : band 8 pair27 322 1 = true := by decide +kernel
private theorem row27_323 : band 8 pair27 323 2 = true := by decide +kernel
private theorem row27_325 : band 8 pair27 325 8 = true := by decide +kernel
private theorem row27_333 : band 8 pair27 333 1 = true := by decide +kernel
private theorem row27_334 : band 8 pair27 334 2 = true := by decide +kernel
private theorem row27_336 : band 8 pair27 336 1 = true := by decide +kernel
private theorem row27_337 : band 8 pair27 337 1 = true := by decide +kernel
private theorem row27_338 : band 8 pair27 338 2 = true := by decide +kernel
private theorem row27_340 : band 8 pair27 340 30 = true := by decide +kernel
private theorem row27_370 : band 8 pair27 370 5 = true := by decide +kernel
private theorem row27_375 : band 8 pair27 375 1 = true := by decide +kernel
private theorem row27_376 : band 8 pair27 376 2 = true := by decide +kernel
private theorem row27_378 : band 8 pair27 378 1 = true := by decide +kernel
private theorem row27_379 : band 8 pair27 379 10 = true := by decide +kernel
private theorem row27_389 : band 8 pair27 389 1 = true := by decide +kernel
private theorem row27_390 : band 8 pair27 390 3 = true := by decide +kernel
private theorem row27_393 : suffix 8 pair27 393 = true := by decide +kernel

private theorem row27 : firstRow sixth8 seventh8 8 ⟨1,1,4,2,0,0,0,0⟩ = true :=
  join (stitch row27_0 (stitch row27_241 (stitch row27_253 (stitch row27_254 (stitch row27_256 (stitch row27_265 (stitch row27_319 (stitch row27_322 (stitch row27_323 (stitch row27_325 (stitch row27_333 (stitch row27_334 (stitch row27_336 (stitch row27_337 (stitch row27_338 (stitch row27_340 (stitch row27_370 (stitch row27_375 (stitch row27_376 (stitch row27_378 (stitch row27_379 (stitch row27_389 (stitch row27_390 (row27_393))))))))))))))))))))))))

private def pair28 := pair sixth8 seventh8 8 ⟨0,2,4,2,0,0,0,0⟩

private theorem row28_0 : band 8 pair28 0 256 = true := by decide +kernel
private theorem row28_256 : band 8 pair28 256 67 = true := by decide +kernel
private theorem row28_323 : band 8 pair28 323 9 = true := by decide +kernel
private theorem row28_332 : band 8 pair28 332 5 = true := by decide +kernel
private theorem row28_337 : band 8 pair28 337 1 = true := by decide +kernel
private theorem row28_338 : band 8 pair28 338 8 = true := by decide +kernel
private theorem row28_346 : band 8 pair28 346 29 = true := by decide +kernel
private theorem row28_375 : band 8 pair28 375 3 = true := by decide +kernel
private theorem row28_378 : band 8 pair28 378 1 = true := by decide +kernel
private theorem row28_379 : band 8 pair28 379 10 = true := by decide +kernel
private theorem row28_389 : band 8 pair28 389 1 = true := by decide +kernel
private theorem row28_390 : band 8 pair28 390 2 = true := by decide +kernel
private theorem row28_392 : band 8 pair28 392 1 = true := by decide +kernel
private theorem row28_393 : band 8 pair28 393 9 = true := by decide +kernel
private theorem row28_402 : suffix 8 pair28 402 = true := by decide +kernel

private theorem row28 : firstRow sixth8 seventh8 8 ⟨0,2,4,2,0,0,0,0⟩ = true :=
  join (stitch row28_0 (stitch row28_256 (stitch row28_323 (stitch row28_332 (stitch row28_337 (stitch row28_338 (stitch row28_346 (stitch row28_375 (stitch row28_378 (stitch row28_379 (stitch row28_389 (stitch row28_390 (stitch row28_392 (stitch row28_393 (row28_402)))))))))))))))

private def pair29 := pair sixth8 seventh8 8 ⟨1,0,5,2,0,0,0,0⟩

private theorem row29_0 : band 8 pair29 0 322 = true := by decide +kernel
private theorem row29_322 : band 8 pair29 322 15 = true := by decide +kernel
private theorem row29_337 : band 8 pair29 337 10 = true := by decide +kernel
private theorem row29_347 : band 8 pair29 347 31 = true := by decide +kernel
private theorem row29_378 : band 8 pair29 378 11 = true := by decide +kernel
private theorem row29_389 : band 8 pair29 389 4 = true := by decide +kernel
private theorem row29_393 : suffix 8 pair29 393 = true := by decide +kernel

private theorem row29 : firstRow sixth8 seventh8 8 ⟨1,0,5,2,0,0,0,0⟩ = true :=
  join (stitch row29_0 (stitch row29_322 (stitch row29_337 (stitch row29_347 (stitch row29_378 (stitch row29_389 (row29_393)))))))

theorem batch8_09 :
    [⟨1,1,4,2,0,0,0,0⟩, ⟨0,2,4,2,0,0,0,0⟩, ⟨1,0,5,2,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row27, row28, row29, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
