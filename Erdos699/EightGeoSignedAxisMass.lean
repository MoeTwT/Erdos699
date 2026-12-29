module

public import Erdos699.EightGeoSignedAxisBound
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The outside lines in the two profiles with twenty-four marks

The middle point of row two lies on two of the four lines, as do all
points of rows zero and one. At most eight points of rows four, six and
seven lie off all four lines. If row two has an endpoint instead, a
single line of offset zero suffices.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFour
open Finset Solo ShortSpan TwentyThree
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

namespace Axis

variable {n j : ℕ} {w : GridPt → ℕ} {side : Bool} {t : ℕ}

theorem double (p : GridPt) (hx : p.2 ≤ 1) (hy : p.1-p.2 ≤ 1) :
    2*w p ≤ four w p := by
  simp [four,charge,proj]
  split_ifs <;> omega

theorem single (p : GridPt) (h : p.2 ≤ 1 ∨ p.1-p.2 ≤ 1) :
    w p ≤ four w p := by
  simp [four,charge,proj]
  split_ifs <;> omega

theorem edge_pay (hp : edge side t ∈ rowPoints n j t) :
    w (edge side t) ≤ pay n j (charge w side 0) t := by
  have he : proj side (edge side t) = 0 := by cases side <;> simp [proj,edge]
  have h := single_le_sum (f:=charge w side 0) (fun _ _ => Nat.zero_le _) hp
  simpa only [pay,massOf,charge,he,ite_true] using h

theorem single_edge (he : rowPoints n j t = {edge side t}) :
    pay n j w t = pay n j (charge w side 0) t := by
  have h : proj side (edge side t) = 0 := by cases side <;> simp [proj,edge]
  simp [pay,massOf,he,charge,h]

theorem outer_sum :
    massOf w (axisOuter n j) = pay n j w 4 + pay n j w 6 + pay n j w 7 := by
  have h46 : Disjoint (rowPoints n j 4) (rowPoints n j 6) := row_disjoint (by decide)
  have h47 : Disjoint (rowPoints n j 4) (rowPoints n j 7) := row_disjoint (by decide)
  have h67 : Disjoint (rowPoints n j 6) (rowPoints n j 7) := row_disjoint (by decide)
  unfold axisOuter massOf
  rw [sum_union (disjoint_union_left.mpr ⟨h47,h67⟩),sum_union h46]
  rfl

theorem inside :
    ∃ I ⊆ axisOuter n j, I.card ≤ 8 ∧
      massOf w (axisOuter n j) ≤ massOf (four w) (axisOuter n j) + massOf w I := by
  let I := (axisOuter n j).filter fun p => 2 ≤ p.2 ∧ 2 ≤ p.1-p.2
  refine ⟨I,filter_subset _ _,?_,?_⟩
  · let V : Finset GridPt := {(4,2),(6,2),(6,3),(6,4),(7,2),(7,3),(7,4),(7,5)}
    have h : I ⊆ V := by
      rintro ⟨u,v⟩ hp
      obtain ⟨hq,hx,hy⟩ := mem_filter.mp hp
      have ht : u = 4 ∨ u = 6 ∨ u = 7 := by
        rcases mem_union.mp hq with hr|hr
        · rcases mem_union.mp hr with hs|hs
          · exact Or.inl (mem_rowPoints.mp hs).1
          · exact Or.inr (Or.inl (mem_rowPoints.mp hs).1)
        exact Or.inr (Or.inr (mem_rowPoints.mp hr).1)
      change 2 ≤ v at hx
      change 2 ≤ u-v at hy
      simp [V]
      omega
    exact (card_le_card h).trans (by decide)
  · unfold massOf I
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro p _
    split
    · exact Nat.le_add_left _ _
    next h =>
      exact (single p (by omega)).trans (Nat.le_add_right _ _)

variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad

omit hr in
theorem zero_charge (side : Bool) :
    pay n j w 0 = pay n j (charge w side 0) 0 := by
  apply sum_congr rfl
  intro p hp
  obtain ⟨hu,hv⟩ := row_bounds hij hj hbad (by decide : 0 < 8) hp
  have he : proj side p = 0 := by unfold proj; split <;> omega
  simp [charge,he]

omit hr in
theorem small {t : ℕ} (ht : t ≤ 1) : 2*pay n j w t ≤ pay n j (four w) t := by
  unfold pay massOf
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hu,hv⟩ := row_bounds hij hj hbad (by omega : t < 8) hp
  exact double p (by omega) (by omega)

include hr in
theorem center_case (hc : rowPoints n j 2 = {(2,1)}) :
    ∃ I ⊆ axisOuter n j, I.card ≤ 8 ∧
      2*(axisRow n j 0 + axisRow n j 1 + axisRow n j 2) + axisRow n j 3 +
      massOf (score n j) (axisOuter n j) ≤ 4000008 + massOf (score n j) I := by
  obtain ⟨I,hi,hi',hw⟩ := inside (n:=n) (j:=j) (w:=score n j)
  refine ⟨I,hi,hi',?_⟩
  have ht := highFour hij hj hbad hr
  rw [split_rows] at ht
  rw [outer_sum (w:=four (score n j))] at hw
  have h0 := small (w:=score n j) hij hj hbad (by decide : 0 ≤ 1)
  have h1 := small (w:=score n j) hij hj hbad (by decide : 1 ≤ 1)
  have h2 : 2*pay n j (score n j) 2 ≤ pay n j (four (score n j)) 2 := by
    unfold pay massOf
    rw [hc,sum_singleton,sum_singleton]
    exact double _ (by decide) (by decide)
  have h3 : pay n j (score n j) 3 ≤ pay n j (four (score n j)) 3 := by
    apply sum_le_sum
    intro p hp
    have he := (mem_rowPoints.mp hp).1
    exact single p (by omega)
  change 2*(pay n j (score n j) 0 + pay n j (score n j) 1 + pay n j (score n j) 2) +
    pay n j (score n j) 3 + _ ≤ _
  clear * - ht h0 h1 h2 h3 hw
  omega

end Axis

open Axis
variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad hr

theorem axis12145 (h1 : (rowPoints n j 1).card = 2) (h2 : (rowPoints n j 2).card = 1)
    (h3 : (rowPoints n j 3).card = 4) (h4 : (rowPoints n j 4).card = 5) :
    (∃ I ⊆ axisOuter n j, I.card ≤ 8 ∧
      2*(axisRow n j 0 + axisRow n j 1 + axisRow n j 2) + axisRow n j 3 +
      massOf (score n j) (axisOuter n j) ≤ 4000008 + massOf (score n j) I) ∨
    (∃ p1 ∈ rowPoints n j 1, ∃ p3 ∈ rowPoints n j 3, ∃ p4 ∈ rowPoints n j 4,
      axisRow n j 0 + score n j p1 + axisRow n j 2 + score n j p3 + score n j p4 ≤ 1000002) := by
  obtain ⟨p,hp⟩ := card_eq_one.mp h2
  obtain ⟨hu,hv⟩ := row_bounds hij hj hbad (by decide : 2 < 8)
    (show p ∈ rowPoints n j 2 by rw [hp]; exact mem_singleton_self _)
  by_cases hmid : p.2 = 1
  · have ep : p = (2,1) := Prod.ext hu hmid
    rw [ep] at hp
    exact Or.inl (center_case hij hj hbad hr hp)
  right
  have hx : ∃ side, p = edge side 2 := by
    rcases (show p.2 = 0 ∨ p.2 = 2 by omega) with h|h
    · exact ⟨false,Prod.ext hu h⟩
    · exact ⟨true,Prod.ext hu h⟩
  obtain ⟨side,rfl⟩ := hx
  have ha := edge_full hij hj hbad (by decide : 1 < 8) h1 side
  have hb := edge_full hij hj hbad (by decide : 3 < 8) h3 side
  have hc := edge_full hij hj hbad (by decide : 4 < 8) h4 side
  refine ⟨_,ha,_,hb,_,hc,?_⟩
  have ht := high hij hj hbad hr side 0 (by decide)
  rw [split_rows] at ht
  have h0 := zero_charge (w:=score n j) hij hj hbad side
  have he := single_edge (w:=score n j) hp
  have ha' := edge_pay (w:=score n j) ha
  have hb' := edge_pay (w:=score n j) hb
  have hc' := edge_pay (w:=score n j) hc
  change pay n j (score n j) 0 + _ + pay n j (score n j) 2 + _ + _ ≤ _
  clear * - ht h0 he ha' hb' hc'
  omega

theorem axis11245 (h1 : (rowPoints n j 1).card = 1)
    (h3 : (rowPoints n j 3).card = 4) (h4 : (rowPoints n j 4).card = 5) :
    ∃ p3 ∈ rowPoints n j 3, ∃ p4 ∈ rowPoints n j 4,
      axisRow n j 0 + axisRow n j 1 + score n j p3 + score n j p4 ≤ 1000002 := by
  obtain ⟨p,hp⟩ := card_eq_one.mp h1
  obtain ⟨hu,hv⟩ := row_bounds hij hj hbad (by decide : 1 < 8)
    (show p ∈ rowPoints n j 1 by rw [hp]; exact mem_singleton_self _)
  have hx : ∃ side, p = edge side 1 := by
    rcases (show p.2 = 0 ∨ p.2 = 1 by omega) with h|h
    · exact ⟨false,Prod.ext hu h⟩
    · exact ⟨true,Prod.ext hu h⟩
  obtain ⟨side,rfl⟩ := hx
  have hb := edge_full hij hj hbad (by decide : 3 < 8) h3 side
  have hc := edge_full hij hj hbad (by decide : 4 < 8) h4 side
  refine ⟨_,hb,_,hc,?_⟩
  have ht := high hij hj hbad hr side 0 (by decide)
  rw [split_rows] at ht
  have h0 := zero_charge (w:=score n j) hij hj hbad side
  have he := single_edge (w:=score n j) hp
  have hb' := edge_pay (w:=score n j) hb
  have hc' := edge_pay (w:=score n j) hc
  change pay n j (score n j) 0 + pay n j (score n j) 1 + _ + _ ≤ _
  clear * - ht h0 he hb' hc'
  omega

end Erdos699.Peaks.Eight.Quint.TwentyFour
