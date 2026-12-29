module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 7, oriented free sections 22 through 24 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair21 := pair sixth7 seventh7 7 ⟨1,1,3,2,0,0,0,0⟩

private theorem row21_0 : band 7 pair21 0 173 = true := by decide +kernel
private theorem row21_173 : band 7 pair21 173 8 = true := by decide +kernel
private theorem row21_181 : band 7 pair21 181 4 = true := by decide +kernel
private theorem row21_185 : band 7 pair21 185 39 = true := by decide +kernel
private theorem row21_224 : band 7 pair21 224 4 = true := by decide +kernel
private theorem row21_228 : band 7 pair21 228 1 = true := by decide +kernel
private theorem row21_229 : band 7 pair21 229 2 = true := by decide +kernel
private theorem row21_231 : band 7 pair21 231 7 = true := by decide +kernel
private theorem row21_238 : band 7 pair21 238 25 = true := by decide +kernel
private theorem row21_263 : suffix 7 pair21 263 = true := by decide +kernel

private theorem row21 : firstRow sixth7 seventh7 7 ⟨1,1,3,2,0,0,0,0⟩ = true :=
  join (stitch row21_0 (stitch row21_173 (stitch row21_181 (stitch row21_185 (stitch row21_224 (stitch row21_228 (stitch row21_229 (stitch row21_231 (stitch row21_238 (row21_263))))))))))

private def pair22 := pair sixth7 seventh7 7 ⟨0,2,3,2,0,0,0,0⟩

private theorem row22_0 : band 7 pair22 0 219 = true := by decide +kernel
private theorem row22_219 : band 7 pair22 219 14 = true := by decide +kernel
private theorem row22_233 : band 7 pair22 233 30 = true := by decide +kernel
private theorem row22_263 : suffix 7 pair22 263 = true := by decide +kernel

private theorem row22 : firstRow sixth7 seventh7 7 ⟨0,2,3,2,0,0,0,0⟩ = true :=
  join (stitch row22_0 (stitch row22_219 (stitch row22_233 (row22_263))))

private def pair23 := pair sixth7 seventh7 7 ⟨1,0,4,2,0,0,0,0⟩

private theorem row23_0 : band 7 pair23 0 229 = true := by decide +kernel
private theorem row23_229 : band 7 pair23 229 22 = true := by decide +kernel
private theorem row23_251 : suffix 7 pair23 251 = true := by decide +kernel

private theorem row23 : firstRow sixth7 seventh7 7 ⟨1,0,4,2,0,0,0,0⟩ = true :=
  join (stitch row23_0 (stitch row23_229 (row23_251)))

theorem batch7_07 :
    [⟨1,1,3,2,0,0,0,0⟩, ⟨0,2,3,2,0,0,0,0⟩, ⟨1,0,4,2,0,0,0,0⟩].all
      (firstRow sixth7 seventh7 7) = true := by
  simp only [List.all_cons, List.all_nil, row21, row22, row23, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
