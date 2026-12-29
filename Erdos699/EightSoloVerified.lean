module

public import Erdos699.EightSoloPartial
public import Erdos699.EightSoloPrimeConditions
public import Erdos699.EightSoloGridFactor

/-!
# Every hypothetical small quartic passes the integer tests

The first row supplies one further zero independently of the number of
distinct labels in the four free rows. The tests use only exact integers.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Quartic025 JointForm.SoloGrid.Contact

set_option Elab.async false
set_option maxHeartbeats 2000000

variable {P : Poly} {R A B C D : Roots} {n j t : ℕ}

private theorem root_check {a b : ℕ} {z w : ℤ} (hk : P.k ≠ 0)
    (h : P.k * z = 6048 * w) (hz : a = b → w = 0) :
    (a != b || z == 0) = true := by
  by_cases e : a = b
  · have hz' : z = 0 := (mul_eq_zero.mp (h.trans (by rw [hz e,mul_zero]))).resolve_left hk
    simp [hz']
  simp [e]

private theorem repeat_ok (hw : RowWitness P n j t R) (hk : P.k ≠ 0) (f : ℕ → ℤ)
    (h : ∀ s : ℕ, P.k * f s = 6048 * (translate P t s).d) : R.repeated f = true := by
  obtain ⟨_,_,_,_,_,hab,hbc,hcd,_,_⟩ := hw
  simp only [Roots.repeated,Bool.and_eq_true]
  exact ⟨⟨root_check hk (h _) (fun e => (hab e).2.1),
    root_check hk (h _) (fun e => (hbc e).2.1)⟩,root_check hk (h _) (fun e => (hcd e).2.1)⟩

theorem section_of_row (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : SmallCurve P n j)
    (ht : t ∈ ({3,4,6,7} : Finset ℕ)) (hw : RowWitness P n j t R) : SectionAt P t R := by
  refine row_factor hw (row_distinct hij hj hbad hr ht hw) ?_
  intro s hs
  rw [hw.2.2.2.2.1] at hs
  exact hc.2.2.2 t (by simp at ht; omega) s (strong_to_large hij hj hbad t hs)

theorem curve_passes (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : SmallCurve P n j)
    (ha : RowWitness P n j 3 A) (hb : RowWitness P n j 4 B)
    (hc6 : RowWitness P n j 6 C) (hd : RowWitness P n j 7 D)
    (fa : SectionAt P 3 A) (fb : SectionAt P 4 B) (fc : SectionAt P 6 C)
    (fd : SectionAt P 7 D) : passes A B C D = true := by
  have h0 : P.val 0 0 = 0 := by
    obtain ⟨s,hs,hle,hg⟩ := visible_mark145 hij hj hbad hr (by decide : 0 < 8)
    have he := Nat.eq_zero_of_le_zero hle
    subst s
    exact hc.2.2.2 0 (by decide) 0 (mem_filter.mpr ⟨hs,hg⟩)
  have hx := axes_clear hij hj hbad hr hc ha hb hc6 hd
  have hleft : (A.a == 0 && B.a == 0 && C.a == 0 && D.a == 0) ≠ true := by
    simpa only [ne_eq,Bool.and_eq_true,beq_iff_eq,and_assoc] using hx.1
  have hright : (A.d == 3 && B.d == 4 && C.d == 6 && D.d == 7) ≠ true := by
    simpa only [ne_eq,Bool.and_eq_true,beq_iff_eq,and_assoc] using hx.2
  have neg (x : Bool) (h : x ≠ true) : (!x) = true := by
    cases x
    · rfl
    · exact (h rfl).elim
  have hxy := partialXY fa fb fc fd
  have h1 : checked A B C D = true := by
    simp only [checked,Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · exact neg _ hleft
    · exact neg _ hright
    · exact repeat_ok ha hc.1 _ (partial3 fa fb fc fd h0)
    · exact repeat_ok hb hc.1 _ (partial4 fa fb fc fd h0)
    · exact repeat_ok hc6 hc.1 _ (partial6 fa fb fc fd h0)
    · exact repeat_ok hd hc.1 _ (partial7 fa fb fc fd h0)
    · exact root_check hc.1 (hxy _) (fun e => (ha.2.2.2.2.2.2.2.2.1 e).2.2.1)
    · exact root_check hc.1 (hxy _) (fun e => (ha.2.2.2.2.2.2.2.2.2 e).2.2.1)
  obtain ⟨s,hs,hle,hg⟩ := visible_mark145 hij hj hbad hr (by decide : 1 < 8)
  have hv : P.val 1 s = 0 := hc.2.2.2 1 (by decide) s (mem_filter.mpr ⟨hs,hg⟩)
  have ht : test1 A B C D s = 0 :=
    (mul_eq_zero.mp ((partial1 fa fb fc fd h0 s).trans (by rw [hv,mul_zero]))).resolve_left hc.1
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl <;> simp [passes,h1,ht]

end Erdos699.Peaks.Eight.Solo
