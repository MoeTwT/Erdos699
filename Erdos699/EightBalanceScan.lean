module

public import Erdos699.EightFiveLookup

/-!
# A third anchor for a quintic with at least eighteen free marks

The previous two anchors and the repeated-point equations still allow
four oriented tuples. The zero at (2,v) must give the same affine
quotient as the repeated label 1+u on row three, if that label repeats.
The test uses no division by an unknown value.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Balance
open FiveScan

set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 50000

def V2 (A B C D : Roots) (y : ℤ) :=
  840*A.val y - 840*B.val y + 420*C.val y - 168*D.val y

def third (A B C D : Roots) (u v : ℕ) : Prop :=
  let z := equation A B C D u (3,1+u)
  z.1 * ((v:ℤ)-2*u) = (V2 A B C D v - 2*V1 A B C D u + V0 A B C D 0) * z.2

instance (A B C D : Roots) (u v : ℕ) : Decidable (third A B C D u v) := by
  unfold third
  infer_instance

private def possible (A B C D : Roots) (u : ℕ) : Bool :=
  passes A B C D u && (decide (A.labels.count (1+u) ≤ 1) ||
    (List.range 3).any (fun v => decide (third A B C D u v)))

private def scan (A : Roots) : Bool :=
  (rows 4).all fun B =>
    decide (A.count+B.count+10 < 18) ||
    (sixth (3*B.total-2*A.total)).all fun C =>
      decide (A.count+B.count+C.count+5 < 18) ||
      (seventh (500*(4*B.total-3*A.total)+(A.pair+2*C.pair-2*B.pair))).all fun D =>
        decide (A.count+B.count+C.count+D.count < 18) ||
        D.pair+2*B.pair != A.pair+2*C.pair ||
        (!possible A B C D 0 && !possible A B C D 1)

private theorem checked : (rows 3).all scan = true := by decide +kernel

private theorem count_bound (R : Roots) : R.count ≤ 5 := by
  unfold Roots.count
  split_ifs <;> decide

theorem large_sections {A B C D : Roots} {u v : ℕ} (ha : A.sorted 3) (hb : B.sorted 4)
    (hc : C.sorted 6) (hd : D.sorted 7) (hu : u ≤ 1) (hv : v ≤ 2)
    (he : 18 ≤ A.count+B.count+C.count+D.count)
    (h6 : C.total+2*A.total = 3*B.total) (h7 : D.total+3*A.total = 4*B.total)
    (hp : D.pair+2*B.pair = A.pair+2*C.pair) (hyes : passes A B C D u = true)
    (hx : 1 < A.labels.count (1+u) → third A B C D u v) : False := by
  have h := List.all_eq_true.mp checked _ (mem_rows ha)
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
  simp [he.not_gt,hp] at h'
  have hno : possible A B C D u = false := by
    rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl
    · exact h'.1
    · exact h'.2
  have hpass : possible A B C D u = true := by
    rw [possible,hyes,Bool.true_and]
    apply Bool.or_eq_true_iff.mpr
    rcases le_or_gt (A.labels.count (1+u)) 1 with hl|hl
    · exact Or.inl (decide_eq_true hl)
    exact Or.inr (List.any_eq_true.mpr ⟨v,List.mem_range.mpr (by omega),decide_eq_true (hx hl)⟩)
  rw [hpass] at hno
  contradiction

end Erdos699.Peaks.Eight.Quint.Balance
