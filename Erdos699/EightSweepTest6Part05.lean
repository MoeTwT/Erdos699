module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 6, oriented free sections 16 through 18 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair15 := pair sixth6 seventh6 6 ⟨1,2,1,2,0,0,0,0⟩

private theorem row15_0 : band 6 pair15 0 112 = true := by decide +kernel
private theorem row15_112 : band 6 pair15 112 8 = true := by decide +kernel
private theorem row15_120 : band 6 pair15 120 6 = true := by decide +kernel
private theorem row15_126 : band 6 pair15 126 18 = true := by decide +kernel
private theorem row15_144 : band 6 pair15 144 5 = true := by decide +kernel
private theorem row15_149 : band 6 pair15 149 6 = true := by decide +kernel
private theorem row15_155 : suffix 6 pair15 155 = true := by decide +kernel

private theorem row15 : firstRow sixth6 seventh6 6 ⟨1,2,1,2,0,0,0,0⟩ = true :=
  join (stitch row15_0 (stitch row15_112 (stitch row15_120 (stitch row15_126 (stitch row15_144 (stitch row15_149 (row15_155)))))))

private def pair16 := pair sixth6 seventh6 6 ⟨0,3,1,2,0,0,0,0⟩

private theorem row16_0 : band 6 pair16 0 123 = true := by decide +kernel
private theorem row16_123 : band 6 pair16 123 32 = true := by decide +kernel
private theorem row16_155 : suffix 6 pair16 155 = true := by decide +kernel

private theorem row16 : firstRow sixth6 seventh6 6 ⟨0,3,1,2,0,0,0,0⟩ = true :=
  join (stitch row16_0 (stitch row16_123 (row16_155)))

private def pair17 := pair sixth6 seventh6 6 ⟨2,0,2,2,0,0,0,0⟩

private theorem row17_0 : band 6 pair17 0 111 = true := by decide +kernel
private theorem row17_111 : band 6 pair17 111 9 = true := by decide +kernel
private theorem row17_120 : band 6 pair17 120 23 = true := by decide +kernel
private theorem row17_143 : band 6 pair17 143 10 = true := by decide +kernel
private theorem row17_153 : suffix 6 pair17 153 = true := by decide +kernel

private theorem row17 : firstRow sixth6 seventh6 6 ⟨2,0,2,2,0,0,0,0⟩ = true :=
  join (stitch row17_0 (stitch row17_111 (stitch row17_120 (stitch row17_143 (row17_153)))))

theorem batch6_05 :
    [⟨1,2,1,2,0,0,0,0⟩, ⟨0,3,1,2,0,0,0,0⟩, ⟨2,0,2,2,0,0,0,0⟩].all
      (firstRow sixth6 seventh6 6) = true := by
  simp only [List.all_cons, List.all_nil, row15, row16, row17, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
