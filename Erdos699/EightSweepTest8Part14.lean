module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 43 through 45 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair42 := pair sixth8 seventh8 8 ⟨0,3,2,3,0,0,0,0⟩

private theorem row42_0 : band 8 pair42 0 243 = true := by decide +kernel
private theorem row42_243 : band 8 pair42 243 13 = true := by decide +kernel
private theorem row42_256 : band 8 pair42 256 5 = true := by decide +kernel
private theorem row42_261 : band 8 pair42 261 4 = true := by decide +kernel
private theorem row42_265 : band 8 pair42 265 54 = true := by decide +kernel
private theorem row42_319 : band 8 pair42 319 6 = true := by decide +kernel
private theorem row42_325 : band 8 pair42 325 7 = true := by decide +kernel
private theorem row42_332 : band 8 pair42 332 5 = true := by decide +kernel
private theorem row42_337 : band 8 pair42 337 1 = true := by decide +kernel
private theorem row42_338 : band 8 pair42 338 2 = true := by decide +kernel
private theorem row42_340 : band 8 pair42 340 6 = true := by decide +kernel
private theorem row42_346 : band 8 pair42 346 3 = true := by decide +kernel
private theorem row42_349 : band 8 pair42 349 30 = true := by decide +kernel
private theorem row42_379 : band 8 pair42 379 13 = true := by decide +kernel
private theorem row42_392 : band 8 pair42 392 10 = true := by decide +kernel
private theorem row42_402 : suffix 8 pair42 402 = true := by decide +kernel

private theorem row42 : firstRow sixth8 seventh8 8 ⟨0,3,2,3,0,0,0,0⟩ = true :=
  join (stitch row42_0 (stitch row42_243 (stitch row42_256 (stitch row42_261 (stitch row42_265 (stitch row42_319 (stitch row42_325 (stitch row42_332 (stitch row42_337 (stitch row42_338 (stitch row42_340 (stitch row42_346 (stitch row42_349 (stitch row42_379 (stitch row42_392 (row42_402))))))))))))))))

private def pair43 := pair sixth8 seventh8 8 ⟨2,0,3,3,0,0,0,0⟩

private theorem row43_0 : band 8 pair43 0 209 = true := by decide +kernel
private theorem row43_209 : band 8 pair43 209 30 = true := by decide +kernel
private theorem row43_239 : band 8 pair43 239 3 = true := by decide +kernel
private theorem row43_242 : band 8 pair43 242 11 = true := by decide +kernel
private theorem row43_253 : band 8 pair43 253 1 = true := by decide +kernel
private theorem row43_254 : band 8 pair43 254 1 = true := by decide +kernel
private theorem row43_255 : band 8 pair43 255 1 = true := by decide +kernel
private theorem row43_256 : band 8 pair43 256 1 = true := by decide +kernel
private theorem row43_257 : band 8 pair43 257 45 = true := by decide +kernel
private theorem row43_302 : band 8 pair43 302 17 = true := by decide +kernel
private theorem row43_319 : band 8 pair43 319 3 = true := by decide +kernel
private theorem row43_322 : band 8 pair43 322 1 = true := by decide +kernel
private theorem row43_323 : band 8 pair43 323 2 = true := by decide +kernel
private theorem row43_325 : band 8 pair43 325 8 = true := by decide +kernel
private theorem row43_333 : band 8 pair43 333 4 = true := by decide +kernel
private theorem row43_337 : band 8 pair43 337 2 = true := by decide +kernel
private theorem row43_339 : band 8 pair43 339 36 = true := by decide +kernel
private theorem row43_375 : band 8 pair43 375 15 = true := by decide +kernel
private theorem row43_390 : suffix 8 pair43 390 = true := by decide +kernel

private theorem row43 : firstRow sixth8 seventh8 8 ⟨2,0,3,3,0,0,0,0⟩ = true :=
  join (stitch row43_0 (stitch row43_209 (stitch row43_239 (stitch row43_242 (stitch row43_253 (stitch row43_254 (stitch row43_255 (stitch row43_256 (stitch row43_257 (stitch row43_302 (stitch row43_319 (stitch row43_322 (stitch row43_323 (stitch row43_325 (stitch row43_333 (stitch row43_337 (stitch row43_339 (stitch row43_375 (row43_390)))))))))))))))))))

private def pair44 := pair sixth8 seventh8 8 ⟨1,1,3,3,0,0,0,0⟩

private theorem row44_0 : band 8 pair44 0 239 = true := by decide +kernel
private theorem row44_239 : band 8 pair44 239 15 = true := by decide +kernel
private theorem row44_254 : band 8 pair44 254 2 = true := by decide +kernel
private theorem row44_256 : band 8 pair44 256 6 = true := by decide +kernel
private theorem row44_262 : band 8 pair44 262 43 = true := by decide +kernel
private theorem row44_305 : band 8 pair44 305 18 = true := by decide +kernel
private theorem row44_323 : band 8 pair44 323 1 = true := by decide +kernel
private theorem row44_324 : band 8 pair44 324 2 = true := by decide +kernel
private theorem row44_326 : band 8 pair44 326 8 = true := by decide +kernel
private theorem row44_334 : band 8 pair44 334 3 = true := by decide +kernel
private theorem row44_337 : band 8 pair44 337 1 = true := by decide +kernel
private theorem row44_338 : band 8 pair44 338 1 = true := by decide +kernel
private theorem row44_339 : band 8 pair44 339 8 = true := by decide +kernel
private theorem row44_347 : band 8 pair44 347 30 = true := by decide +kernel
private theorem row44_377 : band 8 pair44 377 3 = true := by decide +kernel
private theorem row44_380 : band 8 pair44 380 12 = true := by decide +kernel
private theorem row44_392 : suffix 8 pair44 392 = true := by decide +kernel

private theorem row44 : firstRow sixth8 seventh8 8 ⟨1,1,3,3,0,0,0,0⟩ = true :=
  join (stitch row44_0 (stitch row44_239 (stitch row44_254 (stitch row44_256 (stitch row44_262 (stitch row44_305 (stitch row44_323 (stitch row44_324 (stitch row44_326 (stitch row44_334 (stitch row44_337 (stitch row44_338 (stitch row44_339 (stitch row44_347 (stitch row44_377 (stitch row44_380 (row44_392)))))))))))))))))

theorem batch8_14 :
    [⟨0,3,2,3,0,0,0,0⟩, ⟨2,0,3,3,0,0,0,0⟩, ⟨1,1,3,3,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row42, row43, row44, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
