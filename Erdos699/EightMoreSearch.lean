module

public import Erdos699.EightMoreScan

/-! # Neither anchor label is possible for seventeen distinct free marks -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.FiveScan

set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 50000

private theorem verified17 : (rows 3).all (scanAt 17) = true := by decide +kernel

theorem impossible17 {A B C D : Roots} {u : ℕ}
    (ha : A.sorted 3) (hb : B.sorted 4) (hc : C.sorted 6) (hd : D.sorted 7) (hu : u ≤ 1)
    (heq : A.count+B.count+C.count+D.count = 17)
    (h6 : C.total+2*A.total = 3*B.total) (h7 : D.total+3*A.total = 4*B.total)
    (hp : D.pair+2*B.pair = A.pair+2*C.pair) : passes A B C D u = false :=
  apply_scanAt (List.all_eq_true.mp verified17 _ (mem_rows ha)) hb hc hd hu heq h6 h7 hp

end Erdos699.Peaks.Eight.Quint.FiveScan
