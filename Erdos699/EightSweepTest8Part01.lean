module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 4 through 6 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair3 := pair sixth8 seventh8 8 ⟨0,1,7,0,0,0,0,0⟩

private theorem row3_0 : suffix 8 pair3 0 = true := by decide +kernel

private theorem row3 : firstRow sixth8 seventh8 8 ⟨0,1,7,0,0,0,0,0⟩ = true :=
  join (row3_0)

private def pair4 := pair sixth8 seventh8 8 ⟨0,7,0,1,0,0,0,0⟩

private theorem row4_0 : suffix 8 pair4 0 = true := by decide +kernel

private theorem row4 : firstRow sixth8 seventh8 8 ⟨0,7,0,1,0,0,0,0⟩ = true :=
  join (row4_0)

private def pair5 := pair sixth8 seventh8 8 ⟨0,6,1,1,0,0,0,0⟩

private theorem row5_0 : band 8 pair5 0 251 = true := by decide +kernel
private theorem row5_251 : band 8 pair5 251 1 = true := by decide +kernel
private theorem row5_252 : band 8 pair5 252 10 = true := by decide +kernel
private theorem row5_262 : band 8 pair5 262 73 = true := by decide +kernel
private theorem row5_335 : band 8 pair5 335 51 = true := by decide +kernel
private theorem row5_386 : suffix 8 pair5 386 = true := by decide +kernel

private theorem row5 : firstRow sixth8 seventh8 8 ⟨0,6,1,1,0,0,0,0⟩ = true :=
  join (stitch row5_0 (stitch row5_251 (stitch row5_252 (stitch row5_262 (stitch row5_335 (row5_386))))))

theorem batch8_01 :
    [⟨0,1,7,0,0,0,0,0⟩, ⟨0,7,0,1,0,0,0,0⟩, ⟨0,6,1,1,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row3, row4, row5, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
