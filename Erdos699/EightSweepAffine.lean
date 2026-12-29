module

public import Erdos699.EightSweep
public import Erdos699.EightWideLineFastProof
public import Erdos699.EightWideLineMirror
import all Erdos699.EightWideLineCross
import Mathlib.Tactic.Ring

/-! # First moments along saturated parallel graphs -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep
open Finset MvPolynomial

set_option Elab.async false
set_option maxHeartbeats 2100000

def Law (d : ℕ) (w : Grid) : Prop :=
  ∀ dir : Bool, ∃ A B C : ℤ, ∀ i < 5, (w.line dir i).total = d →
    A ≠ 0 ∧ ((w.line dir i).first:ℤ)*A = B+(if dir then -(i:ℤ) else (i:ℤ))*C

theorem law {w : Grid} {d : ℕ} {F : Biv}
    (ha : Prime F) (he : F.totalDegree = d) (hd : 2 ≤ d) (hw : w.Jets F) :
    Law d w := by
  intro dir
  obtain ⟨A,B,C,_,_,_,hg⟩ := graph_moments ha he hd (slope dir)
  refine ⟨A,B,C,fun i hi hs => ?_⟩
  have h := (hg (intercept dir i) (range 8) (w.line dir i).get
    (line_jets hw dir i (by omega)) ((w.line dir i).total_eq.symm.trans hs)).1
  rw [Row.first_eq]
  exact ⟨h.1,h.2.1⟩

theorem Law.mirror {w : Grid} {d : ℕ} (h : Law d w) : Law d w.mirror := by
  intro dir
  obtain ⟨A,B,C,hh⟩ := h (!dir)
  refine ⟨A,B,-C,fun i hi => ?_⟩
  rw [Grid.line_mirror w dir (by omega : i < 8)]
  intro hs
  refine ⟨(hh i hi hs).1,?_⟩
  rw [(hh i hi hs).2]
  cases dir <;> simp

theorem Law.affine_true {w : Grid} {d : ℕ} (h : Law d w) (dir : Bool) :
    affine d w dir = true := by
  obtain ⟨A,B,C,hh⟩ := h dir
  simp only [affine,List.all_eq_true,List.mem_filter,List.mem_range,beq_iff_eq,
    decide_eq_true_eq]
  rintro i ⟨hi,si⟩ j ⟨hj,sj⟩ k ⟨hk,sk⟩
  apply Int.ofNat_inj.mp
  apply mul_right_cancel₀ (hh i hi si).1
  simp only [Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc,
    (hh i hi si).2,(hh j hj sj).2,(hh k hk sk).2]
  cases dir <;> simp <;> ring

theorem Law.consistent_true {w : Grid} {d : ℕ} (h : Law d w) (hp : passes d w = true) :
    consistent d w = true := by
  rw [consistent, fastPass_of_passes hp, h.affine_true false, h.affine_true true]
  rfl

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
