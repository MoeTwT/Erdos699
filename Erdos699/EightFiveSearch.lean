module

public import Erdos699.EightFiveScanA
public import Erdos699.EightFiveScanB
public import Erdos699.EightFiveScanC
public import Erdos699.EightFiveScanD
public import Erdos699.EightFiveScanE
public import Erdos699.EightFiveScanF
public import Erdos699.EightFiveScanG

/-! # Exhaustion of both anchor labels and the four sorted rows -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.FiveScan

set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 50000

theorem impossible {A B C D : Roots} {u : ℕ}
    (ha : A.sorted 3) (hb : B.sorted 4) (hc : C.sorted 6) (hd : D.sorted 7) (hu : u ≤ 1)
    (hlo : 14 ≤ A.count+B.count+C.count+D.count)
    (hhi : A.count+B.count+C.count+D.count ≤ 16)
    (h6 : C.total+2*A.total = 3*B.total) (h7 : D.total+3*A.total = 4*B.total)
    (hp : D.pair+2*B.pair = A.pair+2*C.pair) : passes A B C D u = false := by
  have hv : (rows 3).all scan = true := by
    have h : rows 3 = batchA ++ batchB ++ batchC ++ batchD ++ batchE ++ batchF ++ batchG := by
      decide +kernel
    simp only [h, List.all_append, verifiedA, verifiedB, verifiedC, verifiedD, verifiedE, verifiedF, verifiedG, Bool.and_self]
  exact apply_scan (List.all_eq_true.mp hv _ (mem_rows ha)) hb hc hd hu hlo hhi h6 h7 hp

end Erdos699.Peaks.Eight.Quint.FiveScan
