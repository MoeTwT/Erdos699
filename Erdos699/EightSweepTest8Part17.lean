module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 52 through 54 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair51 := pair sixth8 seventh8 8 ⟨2,2,0,4,0,0,0,0⟩

private theorem row51_0 : band 8 pair51 0 123 = true := by decide +kernel
private theorem row51_123 : band 8 pair51 123 15 = true := by decide +kernel
private theorem row51_138 : band 8 pair51 138 97 = true := by decide +kernel
private theorem row51_235 : band 8 pair51 235 4 = true := by decide +kernel
private theorem row51_239 : band 8 pair51 239 2 = true := by decide +kernel
private theorem row51_241 : band 8 pair51 241 4 = true := by decide +kernel
private theorem row51_245 : band 8 pair51 245 8 = true := by decide +kernel
private theorem row51_253 : band 8 pair51 253 1 = true := by decide +kernel
private theorem row51_254 : band 8 pair51 254 8 = true := by decide +kernel
private theorem row51_262 : band 8 pair51 262 52 = true := by decide +kernel
private theorem row51_314 : band 8 pair51 314 9 = true := by decide +kernel
private theorem row51_323 : band 8 pair51 323 13 = true := by decide +kernel
private theorem row51_336 : suffix 8 pair51 336 = true := by decide +kernel

private theorem row51 : firstRow sixth8 seventh8 8 ⟨2,2,0,4,0,0,0,0⟩ = true :=
  join (stitch row51_0 (stitch row51_123 (stitch row51_138 (stitch row51_235 (stitch row51_239 (stitch row51_241 (stitch row51_245 (stitch row51_253 (stitch row51_254 (stitch row51_262 (stitch row51_314 (stitch row51_323 (row51_336)))))))))))))

private def pair52 := pair sixth8 seventh8 8 ⟨1,3,0,4,0,0,0,0⟩

private theorem row52_0 : band 8 pair52 0 239 = true := by decide +kernel
private theorem row52_239 : band 8 pair52 239 14 = true := by decide +kernel
private theorem row52_253 : band 8 pair52 253 3 = true := by decide +kernel
private theorem row52_256 : band 8 pair52 256 42 = true := by decide +kernel
private theorem row52_298 : band 8 pair52 298 26 = true := by decide +kernel
private theorem row52_324 : band 8 pair52 324 13 = true := by decide +kernel
private theorem row52_337 : suffix 8 pair52 337 = true := by decide +kernel

private theorem row52 : firstRow sixth8 seventh8 8 ⟨1,3,0,4,0,0,0,0⟩ = true :=
  join (stitch row52_0 (stitch row52_239 (stitch row52_253 (stitch row52_256 (stitch row52_298 (stitch row52_324 (row52_337)))))))

private def pair53 := pair sixth8 seventh8 8 ⟨0,4,0,4,0,0,0,0⟩

private theorem row53_0 : band 8 pair53 0 263 = true := by decide +kernel
private theorem row53_263 : band 8 pair53 263 86 = true := by decide +kernel
private theorem row53_349 : suffix 8 pair53 349 = true := by decide +kernel

private theorem row53 : firstRow sixth8 seventh8 8 ⟨0,4,0,4,0,0,0,0⟩ = true :=
  join (stitch row53_0 (stitch row53_263 (row53_349)))

theorem batch8_17 :
    [⟨2,2,0,4,0,0,0,0⟩, ⟨1,3,0,4,0,0,0,0⟩, ⟨0,4,0,4,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row51, row52, row53, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
