module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 10 through 12 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair9 := pair sixth8 seventh8 8 ⟨1,2,4,1,0,0,0,0⟩

private theorem row9_0 : band 8 pair9 0 218 = true := by decide +kernel
private theorem row9_218 : band 8 pair9 218 22 = true := by decide +kernel
private theorem row9_240 : band 8 pair9 240 9 = true := by decide +kernel
private theorem row9_249 : band 8 pair9 249 3 = true := by decide +kernel
private theorem row9_252 : band 8 pair9 252 1 = true := by decide +kernel
private theorem row9_253 : band 8 pair9 253 2 = true := by decide +kernel
private theorem row9_255 : band 8 pair9 255 7 = true := by decide +kernel
private theorem row9_262 : band 8 pair9 262 39 = true := by decide +kernel
private theorem row9_301 : band 8 pair9 301 17 = true := by decide +kernel
private theorem row9_318 : band 8 pair9 318 1 = true := by decide +kernel
private theorem row9_319 : band 8 pair9 319 2 = true := by decide +kernel
private theorem row9_321 : band 8 pair9 321 1 = true := by decide +kernel
private theorem row9_322 : band 8 pair9 322 1 = true := by decide +kernel
private theorem row9_323 : band 8 pair9 323 2 = true := by decide +kernel
private theorem row9_325 : band 8 pair9 325 7 = true := by decide +kernel
private theorem row9_332 : band 8 pair9 332 1 = true := by decide +kernel
private theorem row9_333 : band 8 pair9 333 1 = true := by decide +kernel
private theorem row9_334 : band 8 pair9 334 2 = true := by decide +kernel
private theorem row9_336 : band 8 pair9 336 1 = true := by decide +kernel
private theorem row9_337 : band 8 pair9 337 32 = true := by decide +kernel
private theorem row9_369 : band 8 pair9 369 4 = true := by decide +kernel
private theorem row9_373 : band 8 pair9 373 1 = true := by decide +kernel
private theorem row9_374 : band 8 pair9 374 1 = true := by decide +kernel
private theorem row9_375 : band 8 pair9 375 2 = true := by decide +kernel
private theorem row9_377 : band 8 pair9 377 1 = true := by decide +kernel
private theorem row9_378 : band 8 pair9 378 10 = true := by decide +kernel
private theorem row9_388 : band 8 pair9 388 1 = true := by decide +kernel
private theorem row9_389 : suffix 8 pair9 389 = true := by decide +kernel

private theorem row9 : firstRow sixth8 seventh8 8 ⟨1,2,4,1,0,0,0,0⟩ = true :=
  join (stitch row9_0 (stitch row9_218 (stitch row9_240 (stitch row9_249 (stitch row9_252 (stitch row9_253 (stitch row9_255 (stitch row9_262 (stitch row9_301 (stitch row9_318 (stitch row9_319 (stitch row9_321 (stitch row9_322 (stitch row9_323 (stitch row9_325 (stitch row9_332 (stitch row9_333 (stitch row9_334 (stitch row9_336 (stitch row9_337 (stitch row9_369 (stitch row9_373 (stitch row9_374 (stitch row9_375 (stitch row9_377 (stitch row9_378 (stitch row9_388 (row9_389))))))))))))))))))))))))))))

private def pair10 := pair sixth8 seventh8 8 ⟨0,3,4,1,0,0,0,0⟩

private theorem row10_0 : band 8 pair10 0 243 = true := by decide +kernel
private theorem row10_243 : band 8 pair10 243 19 = true := by decide +kernel
private theorem row10_262 : band 8 pair10 262 56 = true := by decide +kernel
private theorem row10_318 : band 8 pair10 318 4 = true := by decide +kernel
private theorem row10_322 : band 8 pair10 322 1 = true := by decide +kernel
private theorem row10_323 : band 8 pair10 323 9 = true := by decide +kernel
private theorem row10_332 : band 8 pair10 332 1 = true := by decide +kernel
private theorem row10_333 : band 8 pair10 333 1 = true := by decide +kernel
private theorem row10_334 : band 8 pair10 334 2 = true := by decide +kernel
private theorem row10_336 : band 8 pair10 336 1 = true := by decide +kernel
private theorem row10_337 : band 8 pair10 337 8 = true := by decide +kernel
private theorem row10_345 : band 8 pair10 345 28 = true := by decide +kernel
private theorem row10_373 : band 8 pair10 373 1 = true := by decide +kernel
private theorem row10_374 : band 8 pair10 374 1 = true := by decide +kernel
private theorem row10_375 : band 8 pair10 375 2 = true := by decide +kernel
private theorem row10_377 : band 8 pair10 377 1 = true := by decide +kernel
private theorem row10_378 : band 8 pair10 378 2 = true := by decide +kernel
private theorem row10_380 : band 8 pair10 380 8 = true := by decide +kernel
private theorem row10_388 : band 8 pair10 388 1 = true := by decide +kernel
private theorem row10_389 : band 8 pair10 389 2 = true := by decide +kernel
private theorem row10_391 : band 8 pair10 391 1 = true := by decide +kernel
private theorem row10_392 : band 8 pair10 392 19 = true := by decide +kernel
private theorem row10_411 : suffix 8 pair10 411 = true := by decide +kernel

private theorem row10 : firstRow sixth8 seventh8 8 ⟨0,3,4,1,0,0,0,0⟩ = true :=
  join (stitch row10_0 (stitch row10_243 (stitch row10_262 (stitch row10_318 (stitch row10_322 (stitch row10_323 (stitch row10_332 (stitch row10_333 (stitch row10_334 (stitch row10_336 (stitch row10_337 (stitch row10_345 (stitch row10_373 (stitch row10_374 (stitch row10_375 (stitch row10_377 (stitch row10_378 (stitch row10_380 (stitch row10_388 (stitch row10_389 (stitch row10_391 (stitch row10_392 (row10_411)))))))))))))))))))))))

private def pair11 := pair sixth8 seventh8 8 ⟨1,1,5,1,0,0,0,0⟩

private theorem row11_0 : band 8 pair11 0 255 = true := by decide +kernel
private theorem row11_255 : band 8 pair11 255 64 = true := by decide +kernel
private theorem row11_319 : band 8 pair11 319 3 = true := by decide +kernel
private theorem row11_322 : band 8 pair11 322 1 = true := by decide +kernel
private theorem row11_323 : band 8 pair11 323 10 = true := by decide +kernel
private theorem row11_333 : band 8 pair11 333 1 = true := by decide +kernel
private theorem row11_334 : band 8 pair11 334 3 = true := by decide +kernel
private theorem row11_337 : band 8 pair11 337 32 = true := by decide +kernel
private theorem row11_369 : band 8 pair11 369 4 = true := by decide +kernel
private theorem row11_373 : band 8 pair11 373 1 = true := by decide +kernel
private theorem row11_374 : band 8 pair11 374 1 = true := by decide +kernel
private theorem row11_375 : band 8 pair11 375 2 = true := by decide +kernel
private theorem row11_377 : band 8 pair11 377 1 = true := by decide +kernel
private theorem row11_378 : band 8 pair11 378 10 = true := by decide +kernel
private theorem row11_388 : band 8 pair11 388 1 = true := by decide +kernel
private theorem row11_389 : band 8 pair11 389 6 = true := by decide +kernel
private theorem row11_395 : suffix 8 pair11 395 = true := by decide +kernel

private theorem row11 : firstRow sixth8 seventh8 8 ⟨1,1,5,1,0,0,0,0⟩ = true :=
  join (stitch row11_0 (stitch row11_255 (stitch row11_319 (stitch row11_322 (stitch row11_323 (stitch row11_333 (stitch row11_334 (stitch row11_337 (stitch row11_369 (stitch row11_373 (stitch row11_374 (stitch row11_375 (stitch row11_377 (stitch row11_378 (stitch row11_388 (stitch row11_389 (row11_395)))))))))))))))))

theorem batch8_03 :
    [⟨1,2,4,1,0,0,0,0⟩, ⟨0,3,4,1,0,0,0,0⟩, ⟨1,1,5,1,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row9, row10, row11, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
