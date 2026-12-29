module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 27 through 28 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair26 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,3,0,3,0,0,0,0⟩

private theorem row26_0 : band 6 pair26 0 52 = true := by decide +kernel
private theorem row26_52 : band 6 pair26 52 52 = true := by decide +kernel
private theorem row26_104 : band 6 pair26 104 52 = true := by decide +kernel
private theorem row26_156 : suffix 6 pair26 156 = true := by decide +kernel

private theorem row26 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,3,0,3,0,0,0,0⟩ = true :=
  checked_row (stitch row26_0 (stitch row26_52 (stitch row26_104 (row26_156))))

private def pair27 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨2,0,1,3,0,0,0,0⟩

private theorem row27_0 : band 6 pair27 0 52 = true := by decide +kernel
private theorem row27_52 : band 6 pair27 52 52 = true := by decide +kernel
private theorem row27_104 : band 6 pair27 104 52 = true := by decide +kernel
private theorem row27_156 : suffix 6 pair27 156 = true := by decide +kernel

private theorem row27 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨2,0,1,3,0,0,0,0⟩ = true :=
  checked_row (stitch row27_0 (stitch row27_52 (stitch row27_104 (row27_156))))

theorem batch6_13 :
    [⟨0,3,0,3,0,0,0,0⟩, ⟨2,0,1,3,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row26, row27, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
