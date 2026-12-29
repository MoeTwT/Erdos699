module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 7, oriented free sections 31 through 33 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair30 := pair sixth7 seventh7 7 ⟨2,1,1,3,0,0,0,0⟩

private theorem row30_0 : band 7 pair30 0 102 = true := by decide +kernel
private theorem row30_102 : band 7 pair30 102 60 = true := by decide +kernel
private theorem row30_162 : band 7 pair30 162 11 = true := by decide +kernel
private theorem row30_173 : band 7 pair30 173 2 = true := by decide +kernel
private theorem row30_175 : band 7 pair30 175 7 = true := by decide +kernel
private theorem row30_182 : band 7 pair30 182 32 = true := by decide +kernel
private theorem row30_214 : band 7 pair30 214 15 = true := by decide +kernel
private theorem row30_229 : suffix 7 pair30 229 = true := by decide +kernel

private theorem row30 : firstRow sixth7 seventh7 7 ⟨2,1,1,3,0,0,0,0⟩ = true :=
  join (stitch row30_0 (stitch row30_102 (stitch row30_162 (stitch row30_173 (stitch row30_175 (stitch row30_182 (stitch row30_214 (row30_229))))))))

private def pair31 := pair sixth7 seventh7 7 ⟨1,2,1,3,0,0,0,0⟩

private theorem row31_0 : band 7 pair31 0 162 = true := by decide +kernel
private theorem row31_162 : band 7 pair31 162 14 = true := by decide +kernel
private theorem row31_176 : band 7 pair31 176 8 = true := by decide +kernel
private theorem row31_184 : band 7 pair31 184 44 = true := by decide +kernel
private theorem row31_228 : band 7 pair31 228 12 = true := by decide +kernel
private theorem row31_240 : suffix 7 pair31 240 = true := by decide +kernel

private theorem row31 : firstRow sixth7 seventh7 7 ⟨1,2,1,3,0,0,0,0⟩ = true :=
  join (stitch row31_0 (stitch row31_162 (stitch row31_176 (stitch row31_184 (stitch row31_228 (row31_240))))))

private def pair32 := pair sixth7 seventh7 7 ⟨0,3,1,3,0,0,0,0⟩

private theorem row32_0 : band 7 pair32 0 185 = true := by decide +kernel
private theorem row32_185 : band 7 pair32 185 52 = true := by decide +kernel
private theorem row32_237 : suffix 7 pair32 237 = true := by decide +kernel

private theorem row32 : firstRow sixth7 seventh7 7 ⟨0,3,1,3,0,0,0,0⟩ = true :=
  join (stitch row32_0 (stitch row32_185 (row32_237)))

theorem batch7_10 :
    [⟨2,1,1,3,0,0,0,0⟩, ⟨1,2,1,3,0,0,0,0⟩, ⟨0,3,1,3,0,0,0,0⟩].all
      (firstRow sixth7 seventh7 7) = true := by
  simp only [List.all_cons, List.all_nil, row30, row31, row32, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
