module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 7, oriented free sections 13 through 15 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair12 := pair sixth7 seventh7 7 ⟨0,0,6,1,0,0,0,0⟩

private theorem row12_0 : suffix 7 pair12 0 = true := by decide +kernel

private theorem row12 : firstRow sixth7 seventh7 7 ⟨0,0,6,1,0,0,0,0⟩ = true :=
  join (row12_0)

private def pair13 := pair sixth7 seventh7 7 ⟨1,4,0,2,0,0,0,0⟩

private theorem row13_0 : band 7 pair13 0 101 = true := by decide +kernel
private theorem row13_101 : band 7 pair13 101 70 = true := by decide +kernel
private theorem row13_171 : band 7 pair13 171 3 = true := by decide +kernel
private theorem row13_174 : band 7 pair13 174 7 = true := by decide +kernel
private theorem row13_181 : band 7 pair13 181 32 = true := by decide +kernel
private theorem row13_213 : suffix 7 pair13 213 = true := by decide +kernel

private theorem row13 : firstRow sixth7 seventh7 7 ⟨1,4,0,2,0,0,0,0⟩ = true :=
  join (stitch row13_0 (stitch row13_101 (stitch row13_171 (stitch row13_174 (stitch row13_181 (row13_213))))))

private def pair14 := pair sixth7 seventh7 7 ⟨0,5,0,2,0,0,0,0⟩

private theorem row14_0 : suffix 7 pair14 0 = true := by decide +kernel

private theorem row14 : firstRow sixth7 seventh7 7 ⟨0,5,0,2,0,0,0,0⟩ = true :=
  join (row14_0)

theorem batch7_04 :
    [⟨0,0,6,1,0,0,0,0⟩, ⟨1,4,0,2,0,0,0,0⟩, ⟨0,5,0,2,0,0,0,0⟩].all
      (firstRow sixth7 seventh7 7) = true := by
  simp only [List.all_cons, List.all_nil, row12, row13, row14, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
