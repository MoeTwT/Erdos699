module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 7, oriented free sections 19 through 21 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair18 := pair sixth7 seventh7 7 ⟨1,2,2,2,0,0,0,0⟩

private theorem row18_0 : band 7 pair18 0 161 = true := by decide +kernel
private theorem row18_161 : band 7 pair18 161 12 = true := by decide +kernel
private theorem row18_173 : band 7 pair18 173 2 = true := by decide +kernel
private theorem row18_175 : band 7 pair18 175 7 = true := by decide +kernel
private theorem row18_182 : band 7 pair18 182 2 = true := by decide +kernel
private theorem row18_184 : band 7 pair18 184 29 = true := by decide +kernel
private theorem row18_213 : band 7 pair18 213 3 = true := by decide +kernel
private theorem row18_216 : band 7 pair18 216 9 = true := by decide +kernel
private theorem row18_225 : band 7 pair18 225 3 = true := by decide +kernel
private theorem row18_228 : band 7 pair18 228 1 = true := by decide +kernel
private theorem row18_229 : band 7 pair18 229 8 = true := by decide +kernel
private theorem row18_237 : band 7 pair18 237 25 = true := by decide +kernel
private theorem row18_262 : suffix 7 pair18 262 = true := by decide +kernel

private theorem row18 : firstRow sixth7 seventh7 7 ⟨1,2,2,2,0,0,0,0⟩ = true :=
  join (stitch row18_0 (stitch row18_161 (stitch row18_173 (stitch row18_175 (stitch row18_182 (stitch row18_184 (stitch row18_213 (stitch row18_216 (stitch row18_225 (stitch row18_228 (stitch row18_229 (stitch row18_237 (row18_262)))))))))))))

private def pair19 := pair sixth7 seventh7 7 ⟨0,3,2,2,0,0,0,0⟩

private theorem row19_0 : band 7 pair19 0 177 = true := by decide +kernel
private theorem row19_177 : band 7 pair19 177 7 = true := by decide +kernel
private theorem row19_184 : band 7 pair19 184 41 = true := by decide +kernel
private theorem row19_225 : band 7 pair19 225 6 = true := by decide +kernel
private theorem row19_231 : band 7 pair19 231 9 = true := by decide +kernel
private theorem row19_240 : band 7 pair19 240 31 = true := by decide +kernel
private theorem row19_271 : suffix 7 pair19 271 = true := by decide +kernel

private theorem row19 : firstRow sixth7 seventh7 7 ⟨0,3,2,2,0,0,0,0⟩ = true :=
  join (stitch row19_0 (stitch row19_177 (stitch row19_184 (stitch row19_225 (stitch row19_231 (stitch row19_240 (row19_271)))))))

private def pair20 := pair sixth7 seventh7 7 ⟨2,0,3,2,0,0,0,0⟩

private theorem row20_0 : band 7 pair20 0 172 = true := by decide +kernel
private theorem row20_172 : band 7 pair20 172 3 = true := by decide +kernel
private theorem row20_175 : band 7 pair20 175 10 = true := by decide +kernel
private theorem row20_185 : band 7 pair20 185 30 = true := by decide +kernel
private theorem row20_215 : band 7 pair20 215 13 = true := by decide +kernel
private theorem row20_228 : band 7 pair20 228 3 = true := by decide +kernel
private theorem row20_231 : suffix 7 pair20 231 = true := by decide +kernel

private theorem row20 : firstRow sixth7 seventh7 7 ⟨2,0,3,2,0,0,0,0⟩ = true :=
  join (stitch row20_0 (stitch row20_172 (stitch row20_175 (stitch row20_185 (stitch row20_215 (stitch row20_228 (row20_231)))))))

theorem batch7_06 :
    [⟨1,2,2,2,0,0,0,0⟩, ⟨0,3,2,2,0,0,0,0⟩, ⟨2,0,3,2,0,0,0,0⟩].all
      (firstRow sixth7 seventh7 7) = true := by
  simp only [List.all_cons, List.all_nil, row18, row19, row20, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
