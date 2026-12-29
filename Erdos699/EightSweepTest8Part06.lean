module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 19 through 21 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair18 := pair sixth8 seventh8 8 ⟨1,4,1,2,0,0,0,0⟩

private theorem row18_0 : band 8 pair18 0 122 = true := by decide +kernel
private theorem row18_122 : band 8 pair18 122 11 = true := by decide +kernel
private theorem row18_133 : band 8 pair18 133 1 = true := by decide +kernel
private theorem row18_134 : band 8 pair18 134 1 = true := by decide +kernel
private theorem row18_135 : band 8 pair18 135 1 = true := by decide +kernel
private theorem row18_136 : band 8 pair18 136 1 = true := by decide +kernel
private theorem row18_137 : band 8 pair18 137 6 = true := by decide +kernel
private theorem row18_143 : band 8 pair18 143 1 = true := by decide +kernel
private theorem row18_144 : band 8 pair18 144 90 = true := by decide +kernel
private theorem row18_234 : band 8 pair18 234 3 = true := by decide +kernel
private theorem row18_237 : band 8 pair18 237 1 = true := by decide +kernel
private theorem row18_238 : band 8 pair18 238 2 = true := by decide +kernel
private theorem row18_240 : band 8 pair18 240 1 = true := by decide +kernel
private theorem row18_241 : band 8 pair18 241 8 = true := by decide +kernel
private theorem row18_249 : band 8 pair18 249 1 = true := by decide +kernel
private theorem row18_250 : band 8 pair18 250 2 = true := by decide +kernel
private theorem row18_252 : band 8 pair18 252 1 = true := by decide +kernel
private theorem row18_253 : band 8 pair18 253 2 = true := by decide +kernel
private theorem row18_255 : band 8 pair18 255 6 = true := by decide +kernel
private theorem row18_261 : band 8 pair18 261 1 = true := by decide +kernel
private theorem row18_262 : band 8 pair18 262 38 = true := by decide +kernel
private theorem row18_300 : band 8 pair18 300 13 = true := by decide +kernel
private theorem row18_313 : band 8 pair18 313 5 = true := by decide +kernel
private theorem row18_318 : band 8 pair18 318 1 = true := by decide +kernel
private theorem row18_319 : band 8 pair18 319 2 = true := by decide +kernel
private theorem row18_321 : band 8 pair18 321 1 = true := by decide +kernel
private theorem row18_322 : band 8 pair18 322 10 = true := by decide +kernel
private theorem row18_332 : band 8 pair18 332 1 = true := by decide +kernel
private theorem row18_333 : band 8 pair18 333 2 = true := by decide +kernel
private theorem row18_335 : band 8 pair18 335 1 = true := by decide +kernel
private theorem row18_336 : band 8 pair18 336 32 = true := by decide +kernel
private theorem row18_368 : band 8 pair18 368 5 = true := by decide +kernel
private theorem row18_373 : band 8 pair18 373 1 = true := by decide +kernel
private theorem row18_374 : band 8 pair18 374 14 = true := by decide +kernel
private theorem row18_388 : suffix 8 pair18 388 = true := by decide +kernel

private theorem row18 : firstRow sixth8 seventh8 8 ⟨1,4,1,2,0,0,0,0⟩ = true :=
  join (stitch row18_0 (stitch row18_122 (stitch row18_133 (stitch row18_134 (stitch row18_135 (stitch row18_136 (stitch row18_137 (stitch row18_143 (stitch row18_144 (stitch row18_234 (stitch row18_237 (stitch row18_238 (stitch row18_240 (stitch row18_241 (stitch row18_249 (stitch row18_250 (stitch row18_252 (stitch row18_253 (stitch row18_255 (stitch row18_261 (stitch row18_262 (stitch row18_300 (stitch row18_313 (stitch row18_318 (stitch row18_319 (stitch row18_321 (stitch row18_322 (stitch row18_332 (stitch row18_333 (stitch row18_335 (stitch row18_336 (stitch row18_368 (stitch row18_373 (stitch row18_374 (row18_388)))))))))))))))))))))))))))))))))))

private def pair19 := pair sixth8 seventh8 8 ⟨0,5,1,2,0,0,0,0⟩

private theorem row19_0 : band 8 pair19 0 239 = true := by decide +kernel
private theorem row19_239 : band 8 pair19 239 14 = true := by decide +kernel
private theorem row19_253 : band 8 pair19 253 8 = true := by decide +kernel
private theorem row19_261 : band 8 pair19 261 1 = true := by decide +kernel
private theorem row19_262 : band 8 pair19 262 55 = true := by decide +kernel
private theorem row19_317 : band 8 pair19 317 5 = true := by decide +kernel
private theorem row19_322 : band 8 pair19 322 11 = true := by decide +kernel
private theorem row19_333 : band 8 pair19 333 3 = true := by decide +kernel
private theorem row19_336 : band 8 pair19 336 1 = true := by decide +kernel
private theorem row19_337 : band 8 pair19 337 9 = true := by decide +kernel
private theorem row19_346 : band 8 pair19 346 41 = true := by decide +kernel
private theorem row19_387 : suffix 8 pair19 387 = true := by decide +kernel

private theorem row19 : firstRow sixth8 seventh8 8 ⟨0,5,1,2,0,0,0,0⟩ = true :=
  join (stitch row19_0 (stitch row19_239 (stitch row19_253 (stitch row19_261 (stitch row19_262 (stitch row19_317 (stitch row19_322 (stitch row19_333 (stitch row19_336 (stitch row19_337 (stitch row19_346 (row19_387))))))))))))

private def pair20 := pair sixth8 seventh8 8 ⟨2,2,2,2,0,0,0,0⟩

private theorem row20_0 : band 8 pair20 0 119 = true := by decide +kernel
private theorem row20_119 : band 8 pair20 119 2 = true := by decide +kernel
private theorem row20_121 : band 8 pair20 121 9 = true := by decide +kernel
private theorem row20_130 : band 8 pair20 130 3 = true := by decide +kernel
private theorem row20_133 : band 8 pair20 133 1 = true := by decide +kernel
private theorem row20_134 : band 8 pair20 134 1 = true := by decide +kernel
private theorem row20_135 : band 8 pair20 135 2 = true := by decide +kernel
private theorem row20_137 : band 8 pair20 137 53 = true := by decide +kernel
private theorem row20_190 : band 8 pair20 190 27 = true := by decide +kernel
private theorem row20_217 : band 8 pair20 217 2 = true := by decide +kernel
private theorem row20_219 : band 8 pair20 219 3 = true := by decide +kernel
private theorem row20_222 : band 8 pair20 222 12 = true := by decide +kernel
private theorem row20_234 : band 8 pair20 234 1 = true := by decide +kernel
private theorem row20_235 : band 8 pair20 235 1 = true := by decide +kernel
private theorem row20_236 : band 8 pair20 236 2 = true := by decide +kernel
private theorem row20_238 : band 8 pair20 238 1 = true := by decide +kernel
private theorem row20_239 : band 8 pair20 239 1 = true := by decide +kernel
private theorem row20_240 : band 8 pair20 240 1 = true := by decide +kernel
private theorem row20_241 : band 8 pair20 241 7 = true := by decide +kernel
private theorem row20_248 : band 8 pair20 248 1 = true := by decide +kernel
private theorem row20_249 : band 8 pair20 249 1 = true := by decide +kernel
private theorem row20_250 : band 8 pair20 250 2 = true := by decide +kernel
private theorem row20_252 : band 8 pair20 252 1 = true := by decide +kernel
private theorem row20_253 : band 8 pair20 253 1 = true := by decide +kernel
private theorem row20_254 : band 8 pair20 254 7 = true := by decide +kernel
private theorem row20_261 : band 8 pair20 261 32 = true := by decide +kernel
private theorem row20_293 : band 8 pair20 293 5 = true := by decide +kernel
private theorem row20_298 : band 8 pair20 298 2 = true := by decide +kernel
private theorem row20_300 : band 8 pair20 300 1 = true := by decide +kernel
private theorem row20_301 : band 8 pair20 301 1 = true := by decide +kernel
private theorem row20_302 : band 8 pair20 302 1 = true := by decide +kernel
private theorem row20_303 : band 8 pair20 303 1 = true := by decide +kernel
private theorem row20_304 : band 8 pair20 304 10 = true := by decide +kernel
private theorem row20_314 : band 8 pair20 314 4 = true := by decide +kernel
private theorem row20_318 : band 8 pair20 318 1 = true := by decide +kernel
private theorem row20_319 : band 8 pair20 319 2 = true := by decide +kernel
private theorem row20_321 : band 8 pair20 321 1 = true := by decide +kernel
private theorem row20_322 : band 8 pair20 322 1 = true := by decide +kernel
private theorem row20_323 : band 8 pair20 323 9 = true := by decide +kernel
private theorem row20_332 : band 8 pair20 332 1 = true := by decide +kernel
private theorem row20_333 : band 8 pair20 333 2 = true := by decide +kernel
private theorem row20_335 : band 8 pair20 335 1 = true := by decide +kernel
private theorem row20_336 : band 8 pair20 336 33 = true := by decide +kernel
private theorem row20_369 : band 8 pair20 369 4 = true := by decide +kernel
private theorem row20_373 : band 8 pair20 373 3 = true := by decide +kernel
private theorem row20_376 : suffix 8 pair20 376 = true := by decide +kernel

private theorem row20 : firstRow sixth8 seventh8 8 ⟨2,2,2,2,0,0,0,0⟩ = true :=
  join (stitch row20_0 (stitch row20_119 (stitch row20_121 (stitch row20_130 (stitch row20_133 (stitch row20_134 (stitch row20_135 (stitch row20_137 (stitch row20_190 (stitch row20_217 (stitch row20_219 (stitch row20_222 (stitch row20_234 (stitch row20_235 (stitch row20_236 (stitch row20_238 (stitch row20_239 (stitch row20_240 (stitch row20_241 (stitch row20_248 (stitch row20_249 (stitch row20_250 (stitch row20_252 (stitch row20_253 (stitch row20_254 (stitch row20_261 (stitch row20_293 (stitch row20_298 (stitch row20_300 (stitch row20_301 (stitch row20_302 (stitch row20_303 (stitch row20_304 (stitch row20_314 (stitch row20_318 (stitch row20_319 (stitch row20_321 (stitch row20_322 (stitch row20_323 (stitch row20_332 (stitch row20_333 (stitch row20_335 (stitch row20_336 (stitch row20_369 (stitch row20_373 (row20_376))))))))))))))))))))))))))))))))))))))))))))))

theorem batch8_06 :
    [⟨1,4,1,2,0,0,0,0⟩, ⟨0,5,1,2,0,0,0,0⟩, ⟨2,2,2,2,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row18, row19, row20, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
