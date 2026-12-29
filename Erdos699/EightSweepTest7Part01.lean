module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 7, oriented free sections 4 through 6 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair3 := pair sixth7 seventh7 7 ⟨0,6,0,1,0,0,0,0⟩

private theorem row3_0 : suffix 7 pair3 0 = true := by decide +kernel

private theorem row3 : firstRow sixth7 seventh7 7 ⟨0,6,0,1,0,0,0,0⟩ = true :=
  join (row3_0)

private def pair4 := pair sixth7 seventh7 7 ⟨0,5,1,1,0,0,0,0⟩

private theorem row4_0 : band 7 pair4 0 180 = true := by decide +kernel
private theorem row4_180 : band 7 pair4 180 46 = true := by decide +kernel
private theorem row4_226 : suffix 7 pair4 226 = true := by decide +kernel

private theorem row4 : firstRow sixth7 seventh7 7 ⟨0,5,1,1,0,0,0,0⟩ = true :=
  join (stitch row4_0 (stitch row4_180 (row4_226)))

private def pair5 := pair sixth7 seventh7 7 ⟨0,4,2,1,0,0,0,0⟩

private theorem row5_0 : band 7 pair5 0 174 = true := by decide +kernel
private theorem row5_174 : band 7 pair5 174 7 = true := by decide +kernel
private theorem row5_181 : band 7 pair5 181 3 = true := by decide +kernel
private theorem row5_184 : band 7 pair5 184 43 = true := by decide +kernel
private theorem row5_227 : band 7 pair5 227 9 = true := by decide +kernel
private theorem row5_236 : band 7 pair5 236 25 = true := by decide +kernel
private theorem row5_261 : suffix 7 pair5 261 = true := by decide +kernel

private theorem row5 : firstRow sixth7 seventh7 7 ⟨0,4,2,1,0,0,0,0⟩ = true :=
  join (stitch row5_0 (stitch row5_174 (stitch row5_181 (stitch row5_184 (stitch row5_227 (stitch row5_236 (row5_261)))))))

theorem batch7_01 :
    [⟨0,6,0,1,0,0,0,0⟩, ⟨0,5,1,1,0,0,0,0⟩, ⟨0,4,2,1,0,0,0,0⟩].all
      (firstRow sixth7 seventh7 7) = true := by
  simp only [List.all_cons, List.all_nil, row3, row4, row5, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
