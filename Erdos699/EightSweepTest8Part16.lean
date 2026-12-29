module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 49 through 51 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair48 := pair sixth8 seventh8 8 ⟨0,0,5,3,0,0,0,0⟩

private theorem row48_0 : band 8 pair48 0 414 = true := by decide +kernel
private theorem row48_414 : suffix 8 pair48 414 = true := by decide +kernel

private theorem row48 : firstRow sixth8 seventh8 8 ⟨0,0,5,3,0,0,0,0⟩ = true :=
  join (stitch row48_0 (row48_414))

private def pair49 := pair sixth8 seventh8 8 ⟨4,0,0,4,0,0,0,0⟩

private theorem row49_0 : band 8 pair49 0 122 = true := by decide +kernel
private theorem row49_122 : band 8 pair49 122 96 = true := by decide +kernel
private theorem row49_218 : band 8 pair49 218 30 = true := by decide +kernel
private theorem row49_248 : suffix 8 pair49 248 = true := by decide +kernel

private theorem row49 : firstRow sixth8 seventh8 8 ⟨4,0,0,4,0,0,0,0⟩ = true :=
  join (stitch row49_0 (stitch row49_122 (stitch row49_218 (row49_248))))

private def pair50 := pair sixth8 seventh8 8 ⟨3,1,0,4,0,0,0,0⟩

private theorem row50_0 : band 8 pair50 0 122 = true := by decide +kernel
private theorem row50_122 : band 8 pair50 122 13 = true := by decide +kernel
private theorem row50_135 : band 8 pair50 135 84 = true := by decide +kernel
private theorem row50_219 : band 8 pair50 219 19 = true := by decide +kernel
private theorem row50_238 : band 8 pair50 238 1 = true := by decide +kernel
private theorem row50_239 : band 8 pair50 239 2 = true := by decide +kernel
private theorem row50_241 : band 8 pair50 241 12 = true := by decide +kernel
private theorem row50_253 : band 8 pair50 253 49 = true := by decide +kernel
private theorem row50_302 : band 8 pair50 302 22 = true := by decide +kernel
private theorem row50_324 : suffix 8 pair50 324 = true := by decide +kernel

private theorem row50 : firstRow sixth8 seventh8 8 ⟨3,1,0,4,0,0,0,0⟩ = true :=
  join (stitch row50_0 (stitch row50_122 (stitch row50_135 (stitch row50_219 (stitch row50_238 (stitch row50_239 (stitch row50_241 (stitch row50_253 (stitch row50_302 (row50_324))))))))))

theorem batch8_16 :
    [⟨0,0,5,3,0,0,0,0⟩, ⟨4,0,0,4,0,0,0,0⟩, ⟨3,1,0,4,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row48, row49, row50, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
