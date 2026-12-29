module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 55 through 57 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair54 := pair sixth8 seventh8 8 ⟨3,0,1,4,0,0,0,0⟩

private theorem row54_0 : band 8 pair54 0 124 = true := by decide +kernel
private theorem row54_124 : band 8 pair54 124 93 = true := by decide +kernel
private theorem row54_217 : band 8 pair54 217 21 = true := by decide +kernel
private theorem row54_238 : band 8 pair54 238 3 = true := by decide +kernel
private theorem row54_241 : band 8 pair54 241 12 = true := by decide +kernel
private theorem row54_253 : band 8 pair54 253 48 = true := by decide +kernel
private theorem row54_301 : band 8 pair54 301 21 = true := by decide +kernel
private theorem row54_322 : suffix 8 pair54 322 = true := by decide +kernel

private theorem row54 : firstRow sixth8 seventh8 8 ⟨3,0,1,4,0,0,0,0⟩ = true :=
  join (stitch row54_0 (stitch row54_124 (stitch row54_217 (stitch row54_238 (stitch row54_241 (stitch row54_253 (stitch row54_301 (row54_322))))))))

private def pair55 := pair sixth8 seventh8 8 ⟨2,1,1,4,0,0,0,0⟩

private theorem row55_0 : band 8 pair55 0 139 = true := by decide +kernel
private theorem row55_139 : band 8 pair55 139 100 = true := by decide +kernel
private theorem row55_239 : band 8 pair55 239 3 = true := by decide +kernel
private theorem row55_242 : band 8 pair55 242 11 = true := by decide +kernel
private theorem row55_253 : band 8 pair55 253 3 = true := by decide +kernel
private theorem row55_256 : band 8 pair55 256 9 = true := by decide +kernel
private theorem row55_265 : band 8 pair55 265 54 = true := by decide +kernel
private theorem row55_319 : band 8 pair55 319 6 = true := by decide +kernel
private theorem row55_325 : band 8 pair55 325 13 = true := by decide +kernel
private theorem row55_338 : suffix 8 pair55 338 = true := by decide +kernel

private theorem row55 : firstRow sixth8 seventh8 8 ⟨2,1,1,4,0,0,0,0⟩ = true :=
  join (stitch row55_0 (stitch row55_139 (stitch row55_239 (stitch row55_242 (stitch row55_253 (stitch row55_256 (stitch row55_265 (stitch row55_319 (stitch row55_325 (row55_338))))))))))

private def pair56 := pair sixth8 seventh8 8 ⟨1,2,1,4,0,0,0,0⟩

private theorem row56_0 : band 8 pair56 0 241 = true := by decide +kernel
private theorem row56_241 : band 8 pair56 241 13 = true := by decide +kernel
private theorem row56_254 : band 8 pair56 254 2 = true := by decide +kernel
private theorem row56_256 : band 8 pair56 256 6 = true := by decide +kernel
private theorem row56_262 : band 8 pair56 262 60 = true := by decide +kernel
private theorem row56_322 : band 8 pair56 322 11 = true := by decide +kernel
private theorem row56_333 : band 8 pair56 333 6 = true := by decide +kernel
private theorem row56_339 : suffix 8 pair56 339 = true := by decide +kernel

private theorem row56 : firstRow sixth8 seventh8 8 ⟨1,2,1,4,0,0,0,0⟩ = true :=
  join (stitch row56_0 (stitch row56_241 (stitch row56_254 (stitch row56_256 (stitch row56_262 (stitch row56_322 (stitch row56_333 (row56_339))))))))

theorem batch8_18 :
    [⟨3,0,1,4,0,0,0,0⟩, ⟨2,1,1,4,0,0,0,0⟩, ⟨1,2,1,4,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row54, row55, row56, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
