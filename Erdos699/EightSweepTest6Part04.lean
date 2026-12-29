module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 6, oriented free sections 13 through 15 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair12 := pair sixth6 seventh6 6 ⟨1,3,0,2,0,0,0,0⟩

private theorem row12_0 : band 6 pair12 0 111 = true := by decide +kernel
private theorem row12_111 : band 6 pair12 111 9 = true := by decide +kernel
private theorem row12_120 : band 6 pair12 120 1 = true := by decide +kernel
private theorem row12_121 : band 6 pair12 121 53 = true := by decide +kernel
private theorem row12_174 : suffix 6 pair12 174 = true := by decide +kernel

private theorem row12 : firstRow sixth6 seventh6 6 ⟨1,3,0,2,0,0,0,0⟩ = true :=
  join (stitch row12_0 (stitch row12_111 (stitch row12_120 (stitch row12_121 (row12_174)))))

private def pair13 := pair sixth6 seventh6 6 ⟨0,4,0,2,0,0,0,0⟩

private theorem row13_0 : suffix 6 pair13 0 = true := by decide +kernel

private theorem row13 : firstRow sixth6 seventh6 6 ⟨0,4,0,2,0,0,0,0⟩ = true :=
  join (row13_0)

private def pair14 := pair sixth6 seventh6 6 ⟨2,1,1,2,0,0,0,0⟩

private theorem row14_0 : band 6 pair14 0 66 = true := by decide +kernel
private theorem row14_66 : band 6 pair14 66 32 = true := by decide +kernel
private theorem row14_98 : band 6 pair14 98 12 = true := by decide +kernel
private theorem row14_110 : band 6 pair14 110 1 = true := by decide +kernel
private theorem row14_111 : band 6 pair14 111 1 = true := by decide +kernel
private theorem row14_112 : band 6 pair14 112 6 = true := by decide +kernel
private theorem row14_118 : band 6 pair14 118 2 = true := by decide +kernel
private theorem row14_120 : band 6 pair14 120 1 = true := by decide +kernel
private theorem row14_121 : band 6 pair14 121 22 = true := by decide +kernel
private theorem row14_143 : band 6 pair14 143 2 = true := by decide +kernel
private theorem row14_145 : band 6 pair14 145 10 = true := by decide +kernel
private theorem row14_155 : suffix 6 pair14 155 = true := by decide +kernel

private theorem row14 : firstRow sixth6 seventh6 6 ⟨2,1,1,2,0,0,0,0⟩ = true :=
  join (stitch row14_0 (stitch row14_66 (stitch row14_98 (stitch row14_110 (stitch row14_111 (stitch row14_112 (stitch row14_118 (stitch row14_120 (stitch row14_121 (stitch row14_143 (stitch row14_145 (row14_155))))))))))))

theorem batch6_04 :
    [⟨1,3,0,2,0,0,0,0⟩, ⟨0,4,0,2,0,0,0,0⟩, ⟨2,1,1,2,0,0,0,0⟩].all
      (firstRow sixth6 seventh6 6) = true := by
  simp only [List.all_cons, List.all_nil, row12, row13, row14, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
