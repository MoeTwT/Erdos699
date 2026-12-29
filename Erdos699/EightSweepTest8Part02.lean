module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 7 through 9 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair6 := pair sixth8 seventh8 8 ⟨0,5,2,1,0,0,0,0⟩

private theorem row6_0 : band 8 pair6 0 216 = true := by decide +kernel
private theorem row6_216 : band 8 pair6 216 32 = true := by decide +kernel
private theorem row6_248 : band 8 pair6 248 4 = true := by decide +kernel
private theorem row6_252 : band 8 pair6 252 1 = true := by decide +kernel
private theorem row6_253 : band 8 pair6 253 8 = true := by decide +kernel
private theorem row6_261 : band 8 pair6 261 1 = true := by decide +kernel
private theorem row6_262 : band 8 pair6 262 58 = true := by decide +kernel
private theorem row6_320 : band 8 pair6 320 2 = true := by decide +kernel
private theorem row6_322 : band 8 pair6 322 10 = true := by decide +kernel
private theorem row6_332 : band 8 pair6 332 3 = true := by decide +kernel
private theorem row6_335 : band 8 pair6 335 1 = true := by decide +kernel
private theorem row6_336 : band 8 pair6 336 32 = true := by decide +kernel
private theorem row6_368 : band 8 pair6 368 8 = true := by decide +kernel
private theorem row6_376 : band 8 pair6 376 12 = true := by decide +kernel
private theorem row6_388 : suffix 8 pair6 388 = true := by decide +kernel

private theorem row6 : firstRow sixth8 seventh8 8 ⟨0,5,2,1,0,0,0,0⟩ = true :=
  join (stitch row6_0 (stitch row6_216 (stitch row6_248 (stitch row6_252 (stitch row6_253 (stitch row6_261 (stitch row6_262 (stitch row6_320 (stitch row6_322 (stitch row6_332 (stitch row6_335 (stitch row6_336 (stitch row6_368 (stitch row6_376 (row6_388)))))))))))))))

private def pair7 := pair sixth8 seventh8 8 ⟨1,3,3,1,0,0,0,0⟩

private theorem row7_0 : band 8 pair7 0 132 = true := by decide +kernel
private theorem row7_132 : band 8 pair7 132 60 = true := by decide +kernel
private theorem row7_192 : band 8 pair7 192 42 = true := by decide +kernel
private theorem row7_234 : band 8 pair7 234 3 = true := by decide +kernel
private theorem row7_237 : band 8 pair7 237 1 = true := by decide +kernel
private theorem row7_238 : band 8 pair7 238 2 = true := by decide +kernel
private theorem row7_240 : band 8 pair7 240 8 = true := by decide +kernel
private theorem row7_248 : band 8 pair7 248 1 = true := by decide +kernel
private theorem row7_249 : band 8 pair7 249 1 = true := by decide +kernel
private theorem row7_250 : band 8 pair7 250 2 = true := by decide +kernel
private theorem row7_252 : band 8 pair7 252 1 = true := by decide +kernel
private theorem row7_253 : band 8 pair7 253 8 = true := by decide +kernel
private theorem row7_261 : band 8 pair7 261 1 = true := by decide +kernel
private theorem row7_262 : band 8 pair7 262 38 = true := by decide +kernel
private theorem row7_300 : band 8 pair7 300 1 = true := by decide +kernel
private theorem row7_301 : band 8 pair7 301 2 = true := by decide +kernel
private theorem row7_303 : band 8 pair7 303 11 = true := by decide +kernel
private theorem row7_314 : band 8 pair7 314 3 = true := by decide +kernel
private theorem row7_317 : band 8 pair7 317 1 = true := by decide +kernel
private theorem row7_318 : band 8 pair7 318 1 = true := by decide +kernel
private theorem row7_319 : band 8 pair7 319 2 = true := by decide +kernel
private theorem row7_321 : band 8 pair7 321 1 = true := by decide +kernel
private theorem row7_322 : band 8 pair7 322 2 = true := by decide +kernel
private theorem row7_324 : band 8 pair7 324 7 = true := by decide +kernel
private theorem row7_331 : band 8 pair7 331 1 = true := by decide +kernel
private theorem row7_332 : band 8 pair7 332 1 = true := by decide +kernel
private theorem row7_333 : band 8 pair7 333 2 = true := by decide +kernel
private theorem row7_335 : band 8 pair7 335 1 = true := by decide +kernel
private theorem row7_336 : band 8 pair7 336 1 = true := by decide +kernel
private theorem row7_337 : band 8 pair7 337 32 = true := by decide +kernel
private theorem row7_369 : band 8 pair7 369 3 = true := by decide +kernel
private theorem row7_372 : band 8 pair7 372 1 = true := by decide +kernel
private theorem row7_373 : band 8 pair7 373 1 = true := by decide +kernel
private theorem row7_374 : band 8 pair7 374 2 = true := by decide +kernel
private theorem row7_376 : band 8 pair7 376 1 = true := by decide +kernel
private theorem row7_377 : band 8 pair7 377 10 = true := by decide +kernel
private theorem row7_387 : band 8 pair7 387 1 = true := by decide +kernel
private theorem row7_388 : suffix 8 pair7 388 = true := by decide +kernel

private theorem row7 : firstRow sixth8 seventh8 8 ⟨1,3,3,1,0,0,0,0⟩ = true :=
  join (stitch row7_0 (stitch row7_132 (stitch row7_192 (stitch row7_234 (stitch row7_237 (stitch row7_238 (stitch row7_240 (stitch row7_248 (stitch row7_249 (stitch row7_250 (stitch row7_252 (stitch row7_253 (stitch row7_261 (stitch row7_262 (stitch row7_300 (stitch row7_301 (stitch row7_303 (stitch row7_314 (stitch row7_317 (stitch row7_318 (stitch row7_319 (stitch row7_321 (stitch row7_322 (stitch row7_324 (stitch row7_331 (stitch row7_332 (stitch row7_333 (stitch row7_335 (stitch row7_336 (stitch row7_337 (stitch row7_369 (stitch row7_372 (stitch row7_373 (stitch row7_374 (stitch row7_376 (stitch row7_377 (stitch row7_387 (row7_388))))))))))))))))))))))))))))))))))))))

private def pair8 := pair sixth8 seventh8 8 ⟨0,4,3,1,0,0,0,0⟩

private theorem row8_0 : band 8 pair8 0 215 = true := by decide +kernel
private theorem row8_215 : band 8 pair8 215 37 = true := by decide +kernel
private theorem row8_252 : band 8 pair8 252 3 = true := by decide +kernel
private theorem row8_255 : band 8 pair8 255 7 = true := by decide +kernel
private theorem row8_262 : band 8 pair8 262 56 = true := by decide +kernel
private theorem row8_318 : band 8 pair8 318 3 = true := by decide +kernel
private theorem row8_321 : band 8 pair8 321 1 = true := by decide +kernel
private theorem row8_322 : band 8 pair8 322 10 = true := by decide +kernel
private theorem row8_332 : band 8 pair8 332 1 = true := by decide +kernel
private theorem row8_333 : band 8 pair8 333 2 = true := by decide +kernel
private theorem row8_335 : band 8 pair8 335 1 = true := by decide +kernel
private theorem row8_336 : band 8 pair8 336 1 = true := by decide +kernel
private theorem row8_337 : band 8 pair8 337 8 = true := by decide +kernel
private theorem row8_345 : band 8 pair8 345 7 = true := by decide +kernel
private theorem row8_352 : band 8 pair8 352 21 = true := by decide +kernel
private theorem row8_373 : band 8 pair8 373 1 = true := by decide +kernel
private theorem row8_374 : band 8 pair8 374 2 = true := by decide +kernel
private theorem row8_376 : band 8 pair8 376 1 = true := by decide +kernel
private theorem row8_377 : band 8 pair8 377 1 = true := by decide +kernel
private theorem row8_378 : band 8 pair8 378 10 = true := by decide +kernel
private theorem row8_388 : band 8 pair8 388 1 = true := by decide +kernel
private theorem row8_389 : band 8 pair8 389 2 = true := by decide +kernel
private theorem row8_391 : band 8 pair8 391 1 = true := by decide +kernel
private theorem row8_392 : suffix 8 pair8 392 = true := by decide +kernel

private theorem row8 : firstRow sixth8 seventh8 8 ⟨0,4,3,1,0,0,0,0⟩ = true :=
  join (stitch row8_0 (stitch row8_215 (stitch row8_252 (stitch row8_255 (stitch row8_262 (stitch row8_318 (stitch row8_321 (stitch row8_322 (stitch row8_332 (stitch row8_333 (stitch row8_335 (stitch row8_336 (stitch row8_337 (stitch row8_345 (stitch row8_352 (stitch row8_373 (stitch row8_374 (stitch row8_376 (stitch row8_377 (stitch row8_378 (stitch row8_388 (stitch row8_389 (stitch row8_391 (row8_392))))))))))))))))))))))))

theorem batch8_02 :
    [⟨0,5,2,1,0,0,0,0⟩, ⟨1,3,3,1,0,0,0,0⟩, ⟨0,4,3,1,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row6, row7, row8, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
