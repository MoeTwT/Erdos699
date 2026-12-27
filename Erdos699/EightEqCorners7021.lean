module

public import Erdos699.EightEqFirst7021
public import Erdos699.EightEqRank
public import Erdos699.EightHkCut

/-!
# Seventeen forbidden corners from a single four-pole estimate

All seventeen tests use the same determinant inequality. The checks
compare rational numbers and do not sample a bounded range of rows.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord7021
open Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem middle_bounds {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    ProductTree.Valid ((table.drop 116).take 17) (levels n) := by
  unfold ProductTree.Valid table
  simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Hk.corner_valid (v := ⟨583576,820500,0,785000⟩)
      FourPoint.EqualFloor.uniform_rank hin (by decide +kernel),
    Hk.corner_valid (v := ⟨579691,820750,0,785000⟩)
      FourPoint.EqualFloor.uniform_rank hin (by decide +kernel),
    Hk.corner_valid (v := ⟨569717,822250,0,785000⟩)
      FourPoint.EqualFloor.uniform_rank hin (by decide +kernel),
    Hk.corner_valid (v := ⟨551548,828500,0,785000⟩)
      FourPoint.EqualFloor.uniform_rank hin (by decide +kernel),
    Hk.corner_valid (v := ⟨536773,838000,0,785000⟩)
      FourPoint.EqualFloor.uniform_rank hin (by decide +kernel),
    Hk.corner_valid (v := ⟨536473,838250,0,785000⟩)
      FourPoint.EqualFloor.uniform_rank hin (by decide +kernel),
    Hk.corner_valid (v := ⟨530158,844250,0,785000⟩)
      FourPoint.EqualFloor.uniform_rank hin (by decide +kernel),
    Hk.corner_valid (v := ⟨526533,848500,0,785000⟩)
      FourPoint.EqualFloor.uniform_rank hin (by decide +kernel),
    Hk.corner_valid (v := ⟨526338,848750,0,785000⟩)
      FourPoint.EqualFloor.uniform_rank hin (by decide +kernel),
    Hk.corner_valid (v := ⟨522667,854000,0,785000⟩)
      FourPoint.EqualFloor.uniform_rank hin (by decide +kernel),
    Hk.corner_valid (v := ⟨520896,857000,0,785000⟩)
      FourPoint.EqualFloor.uniform_rank hin (by decide +kernel),
    Hk.corner_valid (v := ⟨519836,859000,0,785000⟩)
      FourPoint.EqualFloor.uniform_rank hin (by decide +kernel),
    Hk.corner_valid (v := ⟨519710,859250,0,785000⟩)
      FourPoint.EqualFloor.uniform_rank hin (by decide +kernel),
    Hk.corner_valid (v := ⟨517983,863000,0,785000⟩)
      FourPoint.EqualFloor.uniform_rank hin (by decide +kernel),
    Hk.corner_valid (v := ⟨517878,863250,0,785000⟩)
      FourPoint.EqualFloor.uniform_rank hin (by decide +kernel),
    Hk.corner_valid (v := ⟨515748,869250,0,785000⟩)
      FourPoint.EqualFloor.uniform_rank hin (by decide +kernel),
    Hk.corner_valid (v := ⟨515675,869500,0,785000⟩)
      FourPoint.EqualFloor.uniform_rank hin (by decide +kernel), fun _ => trivial⟩

end Erdos699.Peaks.Eight.Ord7021
