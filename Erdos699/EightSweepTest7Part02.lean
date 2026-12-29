module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 7, oriented free sections 7 through 9 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair6 := pair sixth7 seventh7 7 ⟨1,2,3,1,0,0,0,0⟩

private theorem row6_0 : band 7 pair6 0 168 = true := by decide +kernel
private theorem row6_168 : band 7 pair6 168 5 = true := by decide +kernel
private theorem row6_173 : band 7 pair6 173 7 = true := by decide +kernel
private theorem row6_180 : band 7 pair6 180 2 = true := by decide +kernel
private theorem row6_182 : band 7 pair6 182 31 = true := by decide +kernel
private theorem row6_213 : band 7 pair6 213 10 = true := by decide +kernel
private theorem row6_223 : band 7 pair6 223 2 = true := by decide +kernel
private theorem row6_225 : band 7 pair6 225 2 = true := by decide +kernel
private theorem row6_227 : band 7 pair6 227 1 = true := by decide +kernel
private theorem row6_228 : band 7 pair6 228 2 = true := by decide +kernel
private theorem row6_230 : band 7 pair6 230 7 = true := by decide +kernel
private theorem row6_237 : band 7 pair6 237 21 = true := by decide +kernel
private theorem row6_258 : band 7 pair6 258 6 = true := by decide +kernel
private theorem row6_264 : suffix 7 pair6 264 = true := by decide +kernel

private theorem row6 : firstRow sixth7 seventh7 7 ⟨1,2,3,1,0,0,0,0⟩ = true :=
  join (stitch row6_0 (stitch row6_168 (stitch row6_173 (stitch row6_180 (stitch row6_182 (stitch row6_213 (stitch row6_223 (stitch row6_225 (stitch row6_227 (stitch row6_228 (stitch row6_230 (stitch row6_237 (stitch row6_258 (row6_264))))))))))))))

private def pair7 := pair sixth7 seventh7 7 ⟨0,3,3,1,0,0,0,0⟩

private theorem row7_0 : band 7 pair7 0 184 = true := by decide +kernel
private theorem row7_184 : band 7 pair7 184 41 = true := by decide +kernel
private theorem row7_225 : band 7 pair7 225 4 = true := by decide +kernel
private theorem row7_229 : band 7 pair7 229 8 = true := by decide +kernel
private theorem row7_237 : band 7 pair7 237 3 = true := by decide +kernel
private theorem row7_240 : band 7 pair7 240 22 = true := by decide +kernel
private theorem row7_262 : band 7 pair7 262 13 = true := by decide +kernel
private theorem row7_275 : suffix 7 pair7 275 = true := by decide +kernel

private theorem row7 : firstRow sixth7 seventh7 7 ⟨0,3,3,1,0,0,0,0⟩ = true :=
  join (stitch row7_0 (stitch row7_184 (stitch row7_225 (stitch row7_229 (stitch row7_237 (stitch row7_240 (stitch row7_262 (row7_275))))))))

private def pair8 := pair sixth7 seventh7 7 ⟨1,1,4,1,0,0,0,0⟩

private theorem row8_0 : band 7 pair8 0 209 = true := by decide +kernel
private theorem row8_209 : band 7 pair8 209 16 = true := by decide +kernel
private theorem row8_225 : band 7 pair8 225 4 = true := by decide +kernel
private theorem row8_229 : band 7 pair8 229 11 = true := by decide +kernel
private theorem row8_240 : band 7 pair8 240 22 = true := by decide +kernel
private theorem row8_262 : suffix 7 pair8 262 = true := by decide +kernel

private theorem row8 : firstRow sixth7 seventh7 7 ⟨1,1,4,1,0,0,0,0⟩ = true :=
  join (stitch row8_0 (stitch row8_209 (stitch row8_225 (stitch row8_229 (stitch row8_240 (row8_262))))))

theorem batch7_02 :
    [⟨1,2,3,1,0,0,0,0⟩, ⟨0,3,3,1,0,0,0,0⟩, ⟨1,1,4,1,0,0,0,0⟩].all
      (firstRow sixth7 seventh7 7) = true := by
  simp only [List.all_cons, List.all_nil, row6, row7, row8, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
