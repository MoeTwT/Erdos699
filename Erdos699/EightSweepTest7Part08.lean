module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 7, oriented free sections 25 through 27 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair24 := pair sixth7 seventh7 7 ⟨0,1,4,2,0,0,0,0⟩

private theorem row24_0 : band 7 pair24 0 238 = true := by decide +kernel
private theorem row24_238 : band 7 pair24 238 35 = true := by decide +kernel
private theorem row24_273 : suffix 7 pair24 273 = true := by decide +kernel

private theorem row24 : firstRow sixth7 seventh7 7 ⟨0,1,4,2,0,0,0,0⟩ = true :=
  join (stitch row24_0 (stitch row24_238 (row24_273)))

private def pair25 := pair sixth7 seventh7 7 ⟨0,0,5,2,0,0,0,0⟩

private theorem row25_0 : suffix 7 pair25 0 = true := by decide +kernel

private theorem row25 : firstRow sixth7 seventh7 7 ⟨0,0,5,2,0,0,0,0⟩ = true :=
  join (row25_0)

private def pair26 := pair sixth7 seventh7 7 ⟨2,2,0,3,0,0,0,0⟩

private theorem row26_0 : band 7 pair26 0 94 = true := by decide +kernel
private theorem row26_94 : band 7 pair26 94 66 = true := by decide +kernel
private theorem row26_160 : band 7 pair26 160 12 = true := by decide +kernel
private theorem row26_172 : band 7 pair26 172 3 = true := by decide +kernel
private theorem row26_175 : band 7 pair26 175 38 = true := by decide +kernel
private theorem row26_213 : suffix 7 pair26 213 = true := by decide +kernel

private theorem row26 : firstRow sixth7 seventh7 7 ⟨2,2,0,3,0,0,0,0⟩ = true :=
  join (stitch row26_0 (stitch row26_94 (stitch row26_160 (stitch row26_172 (stitch row26_175 (row26_213))))))

theorem batch7_08 :
    [⟨0,1,4,2,0,0,0,0⟩, ⟨0,0,5,2,0,0,0,0⟩, ⟨2,2,0,3,0,0,0,0⟩].all
      (firstRow sixth7 seventh7 7) = true := by
  simp only [List.all_cons, List.all_nil, row24, row25, row26, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
