module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 7, oriented free sections 16 through 18 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair15 := pair sixth7 seventh7 7 ⟨1,3,1,2,0,0,0,0⟩

private theorem row15_0 : band 7 pair15 0 99 = true := by decide +kernel
private theorem row15_99 : band 7 pair15 99 3 = true := by decide +kernel
private theorem row15_102 : band 7 pair15 102 70 = true := by decide +kernel
private theorem row15_172 : band 7 pair15 172 2 = true := by decide +kernel
private theorem row15_174 : band 7 pair15 174 1 = true := by decide +kernel
private theorem row15_175 : band 7 pair15 175 6 = true := by decide +kernel
private theorem row15_181 : band 7 pair15 181 1 = true := by decide +kernel
private theorem row15_182 : band 7 pair15 182 31 = true := by decide +kernel
private theorem row15_213 : band 7 pair15 213 11 = true := by decide +kernel
private theorem row15_224 : band 7 pair15 224 4 = true := by decide +kernel
private theorem row15_228 : band 7 pair15 228 9 = true := by decide +kernel
private theorem row15_237 : suffix 7 pair15 237 = true := by decide +kernel

private theorem row15 : firstRow sixth7 seventh7 7 ⟨1,3,1,2,0,0,0,0⟩ = true :=
  join (stitch row15_0 (stitch row15_99 (stitch row15_102 (stitch row15_172 (stitch row15_174 (stitch row15_175 (stitch row15_181 (stitch row15_182 (stitch row15_213 (stitch row15_224 (stitch row15_228 (row15_237))))))))))))

private def pair16 := pair sixth7 seventh7 7 ⟨0,4,1,2,0,0,0,0⟩

private theorem row16_0 : band 7 pair16 0 175 = true := by decide +kernel
private theorem row16_175 : band 7 pair16 175 9 = true := by decide +kernel
private theorem row16_184 : band 7 pair16 184 40 = true := by decide +kernel
private theorem row16_224 : band 7 pair16 224 13 = true := by decide +kernel
private theorem row16_237 : band 7 pair16 237 40 = true := by decide +kernel
private theorem row16_277 : suffix 7 pair16 277 = true := by decide +kernel

private theorem row16 : firstRow sixth7 seventh7 7 ⟨0,4,1,2,0,0,0,0⟩ = true :=
  join (stitch row16_0 (stitch row16_175 (stitch row16_184 (stitch row16_224 (stitch row16_237 (row16_277))))))

private def pair17 := pair sixth7 seventh7 7 ⟨2,1,2,2,0,0,0,0⟩

private theorem row17_0 : band 7 pair17 0 94 = true := by decide +kernel
private theorem row17_94 : band 7 pair17 94 63 = true := by decide +kernel
private theorem row17_157 : band 7 pair17 157 4 = true := by decide +kernel
private theorem row17_161 : band 7 pair17 161 11 = true := by decide +kernel
private theorem row17_172 : band 7 pair17 172 1 = true := by decide +kernel
private theorem row17_173 : band 7 pair17 173 1 = true := by decide +kernel
private theorem row17_174 : band 7 pair17 174 1 = true := by decide +kernel
private theorem row17_175 : band 7 pair17 175 7 = true := by decide +kernel
private theorem row17_182 : band 7 pair17 182 30 = true := by decide +kernel
private theorem row17_212 : band 7 pair17 212 3 = true := by decide +kernel
private theorem row17_215 : band 7 pair17 215 9 = true := by decide +kernel
private theorem row17_224 : band 7 pair17 224 3 = true := by decide +kernel
private theorem row17_227 : band 7 pair17 227 3 = true := by decide +kernel
private theorem row17_230 : suffix 7 pair17 230 = true := by decide +kernel

private theorem row17 : firstRow sixth7 seventh7 7 ⟨2,1,2,2,0,0,0,0⟩ = true :=
  join (stitch row17_0 (stitch row17_94 (stitch row17_157 (stitch row17_161 (stitch row17_172 (stitch row17_173 (stitch row17_174 (stitch row17_175 (stitch row17_182 (stitch row17_212 (stitch row17_215 (stitch row17_224 (stitch row17_227 (row17_230))))))))))))))

theorem batch7_05 :
    [⟨1,3,1,2,0,0,0,0⟩, ⟨0,4,1,2,0,0,0,0⟩, ⟨2,1,2,2,0,0,0,0⟩].all
      (firstRow sixth7 seventh7 7) = true := by
  simp only [List.all_cons, List.all_nil, row15, row16, row17, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
