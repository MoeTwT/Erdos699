module

public import Erdos699.EightSoloCurveForce
public import Erdos699.EightSoloInfinity
import all Erdos699.EightSoloCurveForce
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Large residue points outside an arbitrary grid line

A line through two different triangular grid points has nonzero determinant
at (n,j), of size at most 16n. It pays for every point on the line, so
thirteen or fewer large marks off the line yield a quartic with zero
coefficient of Y⁴. The quartic recovers all large marks, even those on
the omitted line. A row with four large marks then gives a contradiction.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset ShortSpan LineCover

set_option Elab.async false
set_option maxHeartbeats 1500000

variable {n j t s : ℕ} {l : Line}

def largeMarks (n j t : ℕ) : Finset ℕ :=
  (marks n j t).filter fun s => 2^145 < Nat.gcd (n-t) (j-s)

def largeCount (n j : ℕ) : ℕ := ∑ t ∈ range 8, (largeMarks n j t).card

private theorem gcd_line (ht : t ≤ n) (hs : s ≤ j) (h : hit t s l) :
    Nat.gcd (n-t) (j-s) ∣ value n j l := by
  let g := Nat.gcd (n-t) (j-s)
  have hn : t ≡ n [MOD g] := (Nat.modEq_iff_dvd' ht).mpr (Nat.gcd_dvd_left _ _)
  have hy : s ≡ j [MOD g] := (Nat.modEq_iff_dvd' hs).mpr (Nat.gcd_dvd_right _ _)
  have ha := ((hn.mul_right l.1.2).add (hy.mul_left l.2.1)).add (Nat.ModEq.refl (l.1.1*l.2.2))
  have hb := ((hn.mul_right l.2.2).add (hy.mul_left l.1.1)).add (Nat.ModEq.refl (l.2.1*l.1.2))
  unfold hit at h
  rw [of_decide_eq_true h] at ha
  have he := ha.symm.trans hb
  exact dvd_add he.symm.dvd' he.dvd'

theorem Poly.force_off_line (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hl : valid l) (hb : (P.val n j).natAbs ≤ 2^145*n^4)
    (hz : ∀ t : ℕ, t < 8 → ∀ s ∈ largeMarks n j t, ¬hit t s l → P.val t s = 0) :
    P.val n j = 0 := by
  obtain ⟨hpos,hu⟩ := value_bounds hij hj hbad hl
  have hsize : (P.val n j).natAbs * value n j l ≤ 2^149*n^5 := by
    apply (Nat.mul_le_mul hb hu).trans_eq
    rw [show (2:ℕ)^149 = 2^145*16 by decide +kernel]
    ring
  apply Int.natAbs_eq_zero.mp
  refine (mul_eq_zero.mp (product_zero hij hj hbad hsize ?_)).resolve_right hpos.ne'
  intro t ht s hs hg
  have hs' := mark_le hij hj hbad ht hs
  by_cases he : hit t s l
  · exact dvd_mul_of_dvd_right (gcd_line (by omega) (by omega) he) _
  have hd := P.grid_dvd (by omega : t ≤ n) (by omega : s ≤ j)
  rw [hz t ht s (mem_filter.mpr ⟨hs,hg⟩) he,sub_zero] at hd
  exact dvd_mul_of_dvd_left (Int.natAbs_dvd_natAbs.mpr hd) _

theorem fourteen_off_line (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hex : ∃ t : ℕ, t < 8 ∧ 4 ≤ (largeMarks n j t).card) {l : Line} (hl : valid l) :
    14 ≤ ∑ t ∈ range 8, ((largeMarks n j t).filter fun s => ¬hit t s l).card := by
  by_contra! h
  let A := fun t => (largeMarks n j t).filter fun s => ¬hit t s l
  let B := (range 8).sigma A
  let S := B.image fun p => (p.1,p.2)
  have count : S.card ≤ 13 := by
    apply card_image_le.trans
    unfold B
    rw [card_sigma]
    exact Nat.le_of_lt_succ h
  have mem (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < 8 ∧ p.2 < 8 := by
    obtain ⟨⟨t,s⟩,hB,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,hs⟩ := mem_sigma.mp hB
    have ht8 := mem_range.mp ht
    have hm : s ∈ marks n j t := (mem_filter.mp (mem_filter.mp hs).1).1
    exact ⟨ht8,(mark_le hij hj hbad ht8 hm).trans_lt ht8⟩
  obtain ⟨P,hk,hne,hz,hb,hgrid⟩ := Box.thirteen_vertical count mem
  have hp : P.val n j = 0 := by
    apply P.force_off_line hij hj hbad hl (hb n j (by omega) (by omega))
    intro t ht s hs he
    apply hz (t,s)
    exact mem_image.mpr ⟨⟨t,s⟩,mem_sigma.mpr
      ⟨mem_range.mpr ht,mem_filter.mpr ⟨hs,he⟩⟩,rfl⟩
  obtain ⟨t,ht,h4⟩ := hex
  exact (Nat.not_succ_le_self 3) (h4.trans (P.three_large hij hj hbad hr ht hne hk hgrid hp))

theorem line_count_bound (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hex : ∃ t : ℕ, t < 8 ∧ 4 ≤ (largeMarks n j t).card) {l : Line} (hl : valid l) :
    (∑ t ∈ range 8, ((largeMarks n j t).filter fun s => hit t s l).card) + 14 ≤
      largeCount n j := by
  apply (Nat.add_le_add_left (fourteen_off_line hij hj hbad hr hex hl) _).trans_eq
  rw [← sum_add_distrib]
  exact sum_congr rfl fun t _ =>
    card_filter_add_card_filter_not (s:=largeMarks n j t) (fun s => hit t s l)

theorem eighteen_large (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hex : ∃ t : ℕ, t < 8 ∧ 4 ≤ (largeMarks n j t).card) : 18 ≤ largeCount n j := by
  obtain ⟨t,ht,h4⟩ := hex
  have ht1 : 1 ≤ t := by
    have sub : largeMarks n j t ⊆ range (t+1) := by
      intro s hs
      exact mem_range.mpr (Nat.lt_succ_of_le (mark_le hij hj hbad ht (mem_filter.mp hs).1))
    have := h4.trans ((card_le_card sub).trans (card_range _).le)
    omega
  let L : Line := ((t,0),(t,1))
  have hv : valid L := ⟨ht,Nat.zero_le _,ht,ht1,by simp [L]⟩
  have hsub : largeMarks n j t ⊆ (largeMarks n j t).filter fun s => hit t s L := by
    intro s hs
    exact mem_filter.mpr ⟨hs,by simp [hit,L,Nat.add_comm]⟩
  have ha := single_le_sum (s:=range 8)
    (f:=fun u => ((largeMarks n j u).filter fun s => hit u s L).card)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr ht)
  have h4' := h4.trans ((card_le_card hsub).trans ha)
  exact (Nat.add_le_add_right h4' 14).trans
    (line_count_bound hij hj hbad hr ⟨t,ht,h4⟩ hv)

theorem eighteen_marks (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hex : ∃ t : ℕ, t < 8 ∧ 4 ≤ (largeMarks n j t).card) : 18 ≤ markCount n j :=
  (eighteen_large hij hj hbad hr hex).trans
    (sum_le_sum fun _ _ => card_filter_le _ _)

end Erdos699.Peaks.Eight.Quartic025
