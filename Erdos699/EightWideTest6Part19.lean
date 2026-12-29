module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 39 through 40 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair38 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,0,2,4,0,0,0,0⟩

private theorem row38_0 : band 6 pair38 0 52 = true := by decide +kernel
private theorem row38_52 : band 6 pair38 52 52 = true := by decide +kernel
private theorem row38_104 : band 6 pair38 104 52 = true := by decide +kernel
private theorem row38_156 : suffix 6 pair38 156 = true := by decide +kernel

private theorem row38 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,0,2,4,0,0,0,0⟩ = true :=
  checked_row (stitch row38_0 (stitch row38_52 (stitch row38_104 (row38_156))))

private def pair39 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨1,0,0,5,0,0,0,0⟩

private theorem row39_0 : band 6 pair39 0 52 = true := by decide +kernel
private theorem row39_52 : band 6 pair39 52 52 = true := by decide +kernel
private theorem row39_104 : band 6 pair39 104 52 = true := by decide +kernel
private theorem row39_156 : suffix 6 pair39 156 = true := by decide +kernel

private theorem row39 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨1,0,0,5,0,0,0,0⟩ = true :=
  checked_row (stitch row39_0 (stitch row39_52 (stitch row39_104 (row39_156))))

theorem batch6_19 :
    [⟨0,0,2,4,0,0,0,0⟩, ⟨1,0,0,5,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row38, row39, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
