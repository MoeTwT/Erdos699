module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 6, oriented free sections 4 through 6 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair3 := pair sixth6 seventh6 6 ⟨0,5,0,1,0,0,0,0⟩

private theorem row3_0 : suffix 6 pair3 0 = true := by decide +kernel

private theorem row3 : firstRow sixth6 seventh6 6 ⟨0,5,0,1,0,0,0,0⟩ = true :=
  join (row3_0)

private def pair4 := pair sixth6 seventh6 6 ⟨0,4,1,1,0,0,0,0⟩

private theorem row4_0 : band 6 pair4 0 155 = true := by decide +kernel
private theorem row4_155 : suffix 6 pair4 155 = true := by decide +kernel

private theorem row4 : firstRow sixth6 seventh6 6 ⟨0,4,1,1,0,0,0,0⟩ = true :=
  join (stitch row4_0 (row4_155))

private def pair5 := pair sixth6 seventh6 6 ⟨1,2,2,1,0,0,0,0⟩

private theorem row5_0 : band 6 pair5 0 110 = true := by decide +kernel
private theorem row5_110 : band 6 pair5 110 8 = true := by decide +kernel
private theorem row5_118 : band 6 pair5 118 2 = true := by decide +kernel
private theorem row5_120 : band 6 pair5 120 1 = true := by decide +kernel
private theorem row5_121 : band 6 pair5 121 22 = true := by decide +kernel
private theorem row5_143 : band 6 pair5 143 2 = true := by decide +kernel
private theorem row5_145 : band 6 pair5 145 1 = true := by decide +kernel
private theorem row5_146 : band 6 pair5 146 6 = true := by decide +kernel
private theorem row5_152 : band 6 pair5 152 1 = true := by decide +kernel
private theorem row5_153 : suffix 6 pair5 153 = true := by decide +kernel

private theorem row5 : firstRow sixth6 seventh6 6 ⟨1,2,2,1,0,0,0,0⟩ = true :=
  join (stitch row5_0 (stitch row5_110 (stitch row5_118 (stitch row5_120 (stitch row5_121 (stitch row5_143 (stitch row5_145 (stitch row5_146 (stitch row5_152 (row5_153))))))))))

theorem batch6_01 :
    [⟨0,5,0,1,0,0,0,0⟩, ⟨0,4,1,1,0,0,0,0⟩, ⟨1,2,2,1,0,0,0,0⟩].all
      (firstRow sixth6 seventh6 6) = true := by
  simp only [List.all_cons, List.all_nil, row3, row4, row5, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
