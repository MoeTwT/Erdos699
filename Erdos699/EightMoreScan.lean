module

public import Erdos699.EightFiveLookup

/-!
# Quintic sections with a prescribed number of distinct points

At each stage skip partial rows that cannot reach the target even with
five distinct labels in each remaining row. The two moment lookups and
the test for either anchor are the same as in the shorter sections.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.FiveScan

set_option Elab.async false
set_option maxHeartbeats 2000000

def scanAt (n : ℕ) (A : Roots) : Bool :=
  (rows 4).all fun B =>
    decide (A.count+B.count+10 < n) ||
    (sixth (3*B.total-2*A.total)).all fun C =>
      decide (A.count+B.count+C.count+5 < n) ||
      (seventh (500*(4*B.total-3*A.total)+(A.pair+2*C.pair-2*B.pair))).all fun D =>
        A.count+B.count+C.count+D.count != n ||
        D.pair+2*B.pair != A.pair+2*C.pair ||
        (!passes A B C D 0 && !passes A B C D 1)

private theorem count_bound (R : Roots) : R.count ≤ 5 := by
  unfold Roots.count
  split_ifs <;> decide

theorem apply_scanAt {A B C D : Roots} {u n : ℕ} (h : scanAt n A = true)
    (hb : B.sorted 4) (hc : C.sorted 6) (hd : D.sorted 7) (hu : u ≤ 1)
    (heq : A.count+B.count+C.count+D.count = n)
    (h6 : C.total+2*A.total = 3*B.total) (h7 : D.total+3*A.total = 4*B.total)
    (hp : D.pair+2*B.pair = A.pair+2*C.pair) : passes A B C D u = false := by
  have hC : C ∈ sixth (3*B.total-2*A.total) := by
    rw [show 3*B.total-2*A.total = C.total by omega]
    exact mem_sixth hc
  have hD : D ∈ seventh (500*(4*B.total-3*A.total)+(A.pair+2*C.pair-2*B.pair)) := by
    rw [show 4*B.total-3*A.total = D.total by omega,
        show A.pair+2*C.pair-2*B.pair = D.pair by omega]
    exact mem_seventh hd
  have hBC := count_bound C
  have hBD := count_bound D
  have hB := Bool.or_eq_true_iff.mp (List.all_eq_true.mp h B (mem_rows hb))
  have hBC' := Bool.or_eq_true_iff.mp (List.all_eq_true.mp
    (hB.resolve_left (by rw [decide_eq_true_eq]; omega)) C hC)
  have h' := List.all_eq_true.mp (hBC'.resolve_left (by rw [decide_eq_true_eq]; omega)) D hD
  simp [heq,hp] at h'
  rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl
  · exact h'.1
  · exact h'.2

end Erdos699.Peaks.Eight.Quint.FiveScan
