module

public import Erdos699.EightSoloCurveScanA
public import Erdos699.EightSoloCurveScanB
public import Erdos699.EightSoloCurveScanC
public import Erdos699.EightSoloCurveScanD

/-! # The four saturated restrictions cannot pass the integer tests -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo.Search

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

private theorem verified : (rows 3).all scan = true := by
  have h : rows 3 = batchA ++ batchB ++ batchC ++ batchD := by decide +kernel
  rw [h,List.all_append,List.all_append,List.all_append,verifiedA,verifiedB,verifiedC,verifiedD]
  rfl

theorem impossible {A B C D : Roots} (ha : sorted 3 A)
    (hb : sorted 4 B) (hc : sorted 6 C) (hd : sorted 7 D)
    (hlo : 13 ≤ A.count+B.count+C.count+D.count)
    (h6 : C.total+2*A.total = 3*B.total) (h7 : D.total+3*A.total = 4*B.total)
    (hp : D.pair+2*B.pair = A.pair+2*C.pair) : passes A B C D = false :=
  apply_scan (List.all_eq_true.mp verified _ (mem_rows ha)) hb hc hd hlo h6 h7 hp

end Erdos699.Peaks.Eight.Solo.Search
