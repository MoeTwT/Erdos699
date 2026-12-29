module

public import Erdos699.EightWideLineBridge
import Mathlib.Tactic.Ring

/-!
# Why the crossing tests are necessary

The four vertical restrictions have a common leading coefficient A.
For each of the other two directions the saturated restrictions have a
common leading coefficient B in that direction. At every crossing the
two unscaled products u and v must satisfy A u = B v. Pairwise products
remove both scalars without dividing by either of the values.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide
open Finset MvPolynomial

set_option Elab.async false
set_option maxHeartbeats 1400000

private def slope (dir : Bool) : ℤ := if dir then 1 else 0
private def intercept (dir : Bool) (i : ℕ) : ℤ := if dir then -(i:ℤ) else (i:ℤ)

private theorem height_eq (dir : Bool) (i t : ℕ) :
    slope dir * t + intercept dir i = height dir i t := by
  cases dir <;> simp [height,slope,intercept,sub_eq_add_neg]

private theorem line_jets {w : Grid} {F : Biv} (hw : w.Jets F)
    (dir : Bool) (i : ℕ) (hi : i < 8) :
    ∀ t ∈ range 8, ∀ e : Exp2, e 0 + e 1 < (w.line dir i).get t →
      (shiftAt ![(t:ℤ),slope dir * t + intercept dir i] F).coeff e = 0 := by
  intro t ht e h
  have ht' := mem_range.mp ht
  rw [Grid.line,Row.get_ofFun _ ht'] at h
  by_cases hit : i ≤ t
  · rw [ite_eq_left hit] at h
    rw [height_eq]
    cases dir
    · exact hw t ht' i hi e h
    · rw [show height true i t = ((t-i:ℕ):ℤ) by simp [height,Nat.cast_sub hit]]
      exact hw t ht' (t-i) (by omega) e h
  · rw [ite_eq_right hit] at h
    omega

theorem Grid.fits_true {w : Grid} {F : Biv} {d : ℕ}
    (ha : Prime F) (he : F.totalDegree = d) (hd : 2 ≤ d) (hw : w.Jets F) :
    w.fits d = true := by
  rw [Grid.fits_iff]
  intro dir i hi
  rw [Row.total_eq]
  exact line_order_le ha he hd _ _ (range 8) _ (line_jets hw dir i hi)

private theorem compatible_true {A B : ℤ} (ha : A ≠ 0) (p : ℤ × ℤ) (L : List (ℤ × ℤ))
    (hp : A*p.1 = B*p.2) (hl : ∀ q ∈ L, A*q.1 = B*q.2) :
    compatible p L = true := by
  induction L generalizing p with
  | nil => rfl
  | cons q L ih =>
    have hq := hl q List.mem_cons_self
    have ht := fun r (hr : r ∈ L) => hl r (List.mem_cons_of_mem _ hr)
    rw [compatible]
    split
    · exact ih q hq ht
    rw [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨mul_left_cancel₀ ha ?_,ih p hp ht⟩
    calc
      _ = A*p.1*q.2 := by ring
      _ = p.2*(B*q.2) := by rw [hp]; ring
      _ = _ := by rw [← hq]; ring

theorem Grid.aligned_true {w : Grid} {F : Biv} {d : ℕ}
    (ha : Prime F) (he : F.totalDegree = d) (hd : 2 ≤ d) (hw : w.Jets F) (hs : w.Full d)
    (dir : Bool) : w.aligned d dir = true := by
  obtain ⟨A,_,_,_,_,_,hn,hv⟩ := Grid.free_sections ha he hd hw hs
  obtain ⟨B,_,_,_,_,_,hg⟩ := graph_moments ha he hd (slope dir)
  apply compatible_true (B:=B) hn _ _ (by simp)
  intro q hq
  obtain ⟨i,hi,hmem⟩ := List.mem_flatMap.mp hq
  have hi8 := List.mem_range.mp hi
  by_cases hs' : (w.line dir i).total = d
  · simp only [Grid.crossings,ite_eq_left hs',List.mem_map] at hmem
    obtain ⟨t,ht,rfl⟩ := hmem
    have hline := (hg (intercept dir i) (range 8) (w.line dir i).get
      (line_jets hw dir i hi8) ((w.line dir i).total_eq.symm.trans hs')).2 (t:ℤ)
    rw [height_eq,← Row.value_eq] at hline
    exact ((hv t ht).2.2 _).symm.trans hline
  · simp [Grid.crossings,hs'] at hmem

theorem Grid.passes_true {w : Grid} {F : Biv} {d : ℕ}
    (ha : Prime F) (he : F.totalDegree = d) (hd : 2 ≤ d) (hw : w.Jets F) (hs : w.Full d) :
    passes d w = true := by
  rw [passes,Grid.fits_true ha he hd hw,Grid.aligned_true ha he hd hw hs false,
    Grid.aligned_true ha he hd hw hs true]
  rfl

end Erdos699.Peaks.Eight.Quint.Wide
