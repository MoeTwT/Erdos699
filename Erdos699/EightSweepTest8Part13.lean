module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 40 through 42 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair39 := pair sixth8 seventh8 8 ⟨3,0,2,3,0,0,0,0⟩

private theorem row39_0 : band 8 pair39 0 121 = true := by decide +kernel
private theorem row39_121 : band 8 pair39 121 13 = true := by decide +kernel
private theorem row39_134 : band 8 pair39 134 3 = true := by decide +kernel
private theorem row39_137 : band 8 pair39 137 80 = true := by decide +kernel
private theorem row39_217 : band 8 pair39 217 4 = true := by decide +kernel
private theorem row39_221 : band 8 pair39 221 14 = true := by decide +kernel
private theorem row39_235 : band 8 pair39 235 3 = true := by decide +kernel
private theorem row39_238 : band 8 pair39 238 1 = true := by decide +kernel
private theorem row39_239 : band 8 pair39 239 1 = true := by decide +kernel
private theorem row39_240 : band 8 pair39 240 1 = true := by decide +kernel
private theorem row39_241 : band 8 pair39 241 1 = true := by decide +kernel
private theorem row39_242 : band 8 pair39 242 10 = true := by decide +kernel
private theorem row39_252 : band 8 pair39 252 1 = true := by decide +kernel
private theorem row39_253 : band 8 pair39 253 1 = true := by decide +kernel
private theorem row39_254 : band 8 pair39 254 38 = true := by decide +kernel
private theorem row39_292 : band 8 pair39 292 10 = true := by decide +kernel
private theorem row39_302 : band 8 pair39 302 4 = true := by decide +kernel
private theorem row39_306 : band 8 pair39 306 13 = true := by decide +kernel
private theorem row39_319 : band 8 pair39 319 3 = true := by decide +kernel
private theorem row39_322 : band 8 pair39 322 5 = true := by decide +kernel
private theorem row39_327 : band 8 pair39 327 46 = true := by decide +kernel
private theorem row39_373 : suffix 8 pair39 373 = true := by decide +kernel

private theorem row39 : firstRow sixth8 seventh8 8 ⟨3,0,2,3,0,0,0,0⟩ = true :=
  join (stitch row39_0 (stitch row39_121 (stitch row39_134 (stitch row39_137 (stitch row39_217 (stitch row39_221 (stitch row39_235 (stitch row39_238 (stitch row39_239 (stitch row39_240 (stitch row39_241 (stitch row39_242 (stitch row39_252 (stitch row39_253 (stitch row39_254 (stitch row39_292 (stitch row39_302 (stitch row39_306 (stitch row39_319 (stitch row39_322 (stitch row39_327 (row39_373))))))))))))))))))))))

private def pair40 := pair sixth8 seventh8 8 ⟨2,1,2,3,0,0,0,0⟩

private theorem row40_0 : band 8 pair40 0 125 = true := by decide +kernel
private theorem row40_125 : band 8 pair40 125 12 = true := by decide +kernel
private theorem row40_137 : band 8 pair40 137 9 = true := by decide +kernel
private theorem row40_146 : band 8 pair40 146 75 = true := by decide +kernel
private theorem row40_221 : band 8 pair40 221 17 = true := by decide +kernel
private theorem row40_238 : band 8 pair40 238 1 = true := by decide +kernel
private theorem row40_239 : band 8 pair40 239 1 = true := by decide +kernel
private theorem row40_240 : band 8 pair40 240 1 = true := by decide +kernel
private theorem row40_241 : band 8 pair40 241 1 = true := by decide +kernel
private theorem row40_242 : band 8 pair40 242 8 = true := by decide +kernel
private theorem row40_250 : band 8 pair40 250 2 = true := by decide +kernel
private theorem row40_252 : band 8 pair40 252 1 = true := by decide +kernel
private theorem row40_253 : band 8 pair40 253 1 = true := by decide +kernel
private theorem row40_254 : band 8 pair40 254 1 = true := by decide +kernel
private theorem row40_255 : band 8 pair40 255 1 = true := by decide +kernel
private theorem row40_256 : band 8 pair40 256 7 = true := by decide +kernel
private theorem row40_263 : band 8 pair40 263 38 = true := by decide +kernel
private theorem row40_301 : band 8 pair40 301 2 = true := by decide +kernel
private theorem row40_303 : band 8 pair40 303 3 = true := by decide +kernel
private theorem row40_306 : band 8 pair40 306 13 = true := by decide +kernel
private theorem row40_319 : band 8 pair40 319 1 = true := by decide +kernel
private theorem row40_320 : band 8 pair40 320 2 = true := by decide +kernel
private theorem row40_322 : band 8 pair40 322 1 = true := by decide +kernel
private theorem row40_323 : band 8 pair40 323 1 = true := by decide +kernel
private theorem row40_324 : band 8 pair40 324 1 = true := by decide +kernel
private theorem row40_325 : band 8 pair40 325 8 = true := by decide +kernel
private theorem row40_333 : band 8 pair40 333 1 = true := by decide +kernel
private theorem row40_334 : band 8 pair40 334 2 = true := by decide +kernel
private theorem row40_336 : band 8 pair40 336 1 = true := by decide +kernel
private theorem row40_337 : band 8 pair40 337 9 = true := by decide +kernel
private theorem row40_346 : band 8 pair40 346 31 = true := by decide +kernel
private theorem row40_377 : suffix 8 pair40 377 = true := by decide +kernel

private theorem row40 : firstRow sixth8 seventh8 8 ⟨2,1,2,3,0,0,0,0⟩ = true :=
  join (stitch row40_0 (stitch row40_125 (stitch row40_137 (stitch row40_146 (stitch row40_221 (stitch row40_238 (stitch row40_239 (stitch row40_240 (stitch row40_241 (stitch row40_242 (stitch row40_250 (stitch row40_252 (stitch row40_253 (stitch row40_254 (stitch row40_255 (stitch row40_256 (stitch row40_263 (stitch row40_301 (stitch row40_303 (stitch row40_306 (stitch row40_319 (stitch row40_320 (stitch row40_322 (stitch row40_323 (stitch row40_324 (stitch row40_325 (stitch row40_333 (stitch row40_334 (stitch row40_336 (stitch row40_337 (stitch row40_346 (row40_377))))))))))))))))))))))))))))))))

private def pair41 := pair sixth8 seventh8 8 ⟨1,2,2,3,0,0,0,0⟩

private theorem row41_0 : band 8 pair41 0 138 = true := by decide +kernel
private theorem row41_138 : band 8 pair41 138 85 = true := by decide +kernel
private theorem row41_223 : band 8 pair41 223 18 = true := by decide +kernel
private theorem row41_241 : band 8 pair41 241 9 = true := by decide +kernel
private theorem row41_250 : band 8 pair41 250 3 = true := by decide +kernel
private theorem row41_253 : band 8 pair41 253 1 = true := by decide +kernel
private theorem row41_254 : band 8 pair41 254 1 = true := by decide +kernel
private theorem row41_255 : band 8 pair41 255 1 = true := by decide +kernel
private theorem row41_256 : band 8 pair41 256 1 = true := by decide +kernel
private theorem row41_257 : band 8 pair41 257 6 = true := by decide +kernel
private theorem row41_263 : band 8 pair41 263 2 = true := by decide +kernel
private theorem row41_265 : band 8 pair41 265 22 = true := by decide +kernel
private theorem row41_287 : band 8 pair41 287 32 = true := by decide +kernel
private theorem row41_319 : band 8 pair41 319 3 = true := by decide +kernel
private theorem row41_322 : band 8 pair41 322 1 = true := by decide +kernel
private theorem row41_323 : band 8 pair41 323 1 = true := by decide +kernel
private theorem row41_324 : band 8 pair41 324 6 = true := by decide +kernel
private theorem row41_330 : band 8 pair41 330 4 = true := by decide +kernel
private theorem row41_334 : band 8 pair41 334 2 = true := by decide +kernel
private theorem row41_336 : band 8 pair41 336 1 = true := by decide +kernel
private theorem row41_337 : band 8 pair41 337 1 = true := by decide +kernel
private theorem row41_338 : band 8 pair41 338 1 = true := by decide +kernel
private theorem row41_339 : band 8 pair41 339 1 = true := by decide +kernel
private theorem row41_340 : band 8 pair41 340 33 = true := by decide +kernel
private theorem row41_373 : band 8 pair41 373 5 = true := by decide +kernel
private theorem row41_378 : band 8 pair41 378 4 = true := by decide +kernel
private theorem row41_382 : band 8 pair41 382 11 = true := by decide +kernel
private theorem row41_393 : suffix 8 pair41 393 = true := by decide +kernel

private theorem row41 : firstRow sixth8 seventh8 8 ⟨1,2,2,3,0,0,0,0⟩ = true :=
  join (stitch row41_0 (stitch row41_138 (stitch row41_223 (stitch row41_241 (stitch row41_250 (stitch row41_253 (stitch row41_254 (stitch row41_255 (stitch row41_256 (stitch row41_257 (stitch row41_263 (stitch row41_265 (stitch row41_287 (stitch row41_319 (stitch row41_322 (stitch row41_323 (stitch row41_324 (stitch row41_330 (stitch row41_334 (stitch row41_336 (stitch row41_337 (stitch row41_338 (stitch row41_339 (stitch row41_340 (stitch row41_373 (stitch row41_378 (stitch row41_382 (row41_393))))))))))))))))))))))))))))

theorem batch8_13 :
    [⟨3,0,2,3,0,0,0,0⟩, ⟨2,1,2,3,0,0,0,0⟩, ⟨1,2,2,3,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row39, row40, row41, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
