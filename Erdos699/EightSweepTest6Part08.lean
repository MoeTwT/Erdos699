module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 6, oriented free sections 25 through 27 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair24 := pair sixth6 seventh6 6 ⟨2,1,0,3,0,0,0,0⟩

private theorem row24_0 : band 6 pair24 0 111 = true := by decide +kernel
private theorem row24_111 : band 6 pair24 111 10 = true := by decide +kernel
private theorem row24_121 : suffix 6 pair24 121 = true := by decide +kernel

private theorem row24 : firstRow sixth6 seventh6 6 ⟨2,1,0,3,0,0,0,0⟩ = true :=
  join (stitch row24_0 (stitch row24_111 (row24_121)))

private def pair25 := pair sixth6 seventh6 6 ⟨1,2,0,3,0,0,0,0⟩

private theorem row25_0 : band 6 pair25 0 121 = true := by decide +kernel
private theorem row25_121 : band 6 pair25 121 25 = true := by decide +kernel
private theorem row25_146 : suffix 6 pair25 146 = true := by decide +kernel

private theorem row25 : firstRow sixth6 seventh6 6 ⟨1,2,0,3,0,0,0,0⟩ = true :=
  join (stitch row25_0 (stitch row25_121 (row25_146)))

private def pair26 := pair sixth6 seventh6 6 ⟨0,3,0,3,0,0,0,0⟩

private theorem row26_0 : suffix 6 pair26 0 = true := by decide +kernel

private theorem row26 : firstRow sixth6 seventh6 6 ⟨0,3,0,3,0,0,0,0⟩ = true :=
  join (row26_0)

theorem batch6_08 :
    [⟨2,1,0,3,0,0,0,0⟩, ⟨1,2,0,3,0,0,0,0⟩, ⟨0,3,0,3,0,0,0,0⟩].all
      (firstRow sixth6 seventh6 6) = true := by
  simp only [List.all_cons, List.all_nil, row24, row25, row26, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
