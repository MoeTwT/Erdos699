module

public import Erdos699.EightUniformTwentySeven
public import Erdos699.EightCentralFactor
public import Erdos699.EightBalancedPrice
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A degree-29 score bound for every support in placement 5102

An excess score at cost at most 460 would produce a prime equation of
degree at most 27. The uniform exclusion of such equations applies
independently of the number of marked points on each row.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Finset Solo ShortSpan
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem cap29_grid {S : Finset GridPt} (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (m : GridPt → ℕ)
    (hc : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ 460) :
    (∑ p ∈ S, m p * TwentyThree.score n j p) ≤ 29000136 := by
  by_contra! h
  obtain ⟨F,hf,_,hi,hb,hz⟩ := Raised.twentyseven_of_score hij hj hbad hr hg hc h
  exact no_prime_twentyseven hij hj hbad hr hf hi hb hz

theorem cap29 (m : GridPt → ℕ)
    (hc : (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ 460) :
    (∑ p ∈ points n j, m p * TwentyThree.score n j p) ≤ 29000136 :=
  cap29_grid hij hj hbad hr (point_bounds hij hj hbad) m hc

end Erdos699.Peaks.Eight.Quint.Geo.High

namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem applies_uniform : Applies (counts n j) (levels n) := by
  intro m hm
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7⟩ := row_prices hij hj hbad hr
  have one (i : ℕ) (hi : i < 8) : 0 < (rowPoints n j i).card := by
    rw [rowPoints_card]
    exact strong_one hij hj hbad (Or.inr (Or.inl hr)) hi
  have top (i : ℕ) (hi : i < 8) : (rowPoints n j i).card ≤ 8 :=
    (rowPoints_le hij hj hbad hi).trans hi
  have b0 := place (i:=0) (n:=n) (j:=j) (x:=low 9 1000000 n 5) m.r0 rfl
    (one 0 (by decide)) (top 0 (by decide)) (by clear * - p0; omega)
  have b1 := place (i:=1) (n:=n) (j:=j) (x:=low 9 1000000 n 3) m.r1 rfl
    (one 1 (by decide)) (top 1 (by decide)) (by clear * - p1; omega)
  have b2 := place (i:=2) (n:=n) (j:=j) (x:=low 9 1000000 n 7) m.r2 rfl
    (one 2 (by decide)) (top 2 (by decide)) (by clear * - p2; omega)
  have b3 := place (i:=3) (n:=n) (j:=j) (x:=0) m.r3 rfl
    (one 3 (by decide)) (top 3 (by decide)) (by clear * - p3; omega)
  have b4 := place (i:=4) (n:=n) (j:=j) (x:=0) m.r4 rfl
    (one 4 (by decide)) (top 4 (by decide)) (by clear * - p4; omega)
  have b5 := place (i:=5) (n:=n) (j:=j) (x:=low 9 1000000 n 2) m.r5 rfl
    (one 5 (by decide)) (top 5 (by decide)) (by clear * - p5; omega)
  have b6 := place (i:=6) (n:=n) (j:=j) (x:=0) m.r6 rfl
    (one 6 (by decide)) (top 6 (by decide)) (by clear * - p6; omega)
  have b7 := place (i:=7) (n:=n) (j:=j) (x:=0) m.r7 rfl
    (one 7 (by decide)) (top 7 (by decide)) (by clear * - p7; omega)
  have z1 := b0.join b1
    (by exact row_disjoint (by decide))
  have z2 := z1.join b2
    (by simp only [disjoint_union_left]; repeat' first | constructor | exact row_disjoint (by decide))
  have z3 := z2.join b3
    (by simp only [disjoint_union_left]; repeat' first | constructor | exact row_disjoint (by decide))
  have z4 := z3.join b4
    (by simp only [disjoint_union_left]; repeat' first | constructor | exact row_disjoint (by decide))
  have z5 := z4.join b5
    (by simp only [disjoint_union_left]; repeat' first | constructor | exact row_disjoint (by decide))
  have z6 := z5.join b6
    (by simp only [disjoint_union_left]; repeat' first | constructor | exact row_disjoint (by decide))
  have z7 := z6.join b7
    (by simp only [disjoint_union_left]; repeat' first | constructor | exact row_disjoint (by decide))
  have hu : rowPoints n j 0 ∪
      rowPoints n j 1 ∪
      rowPoints n j 2 ∪
      rowPoints n j 3 ∪
      rowPoints n j 4 ∪
      rowPoints n j 5 ∪
      rowPoints n j 6 ∪
      rowPoints n j 7 = points n j := by
    ext p
    simp only [mem_union,mem_rowPoints,mem_points]
    constructor
    · rintro (((((((⟨h,hp⟩|⟨h,hp⟩)|⟨h,hp⟩)|⟨h,hp⟩)|⟨h,hp⟩)|⟨h,hp⟩)|⟨h,hp⟩)|⟨h,hp⟩) <;> rw [h] <;> exact ⟨by decide,hp⟩
    · rintro ⟨hp,hs⟩
      have he : p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3 ∨ p.1 = 4 ∨ p.1 = 5 ∨ p.1 = 6 ∨ p.1 = 7 := by omega
      rcases he with h|h|h|h|h|h|h|h <;> simp [h] <;> exact h ▸ hs
  rw [hu] at z7
  obtain ⟨z,⟨u,hc,hs⟩,hv⟩ := z7
  have hb := hs.trans (Geo.High.cap29 hij hj hbad hr u (hc.trans hm))
  change totalCredit (counts n j) m ≤ 840*z + _ at hv
  refine hv.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hb) ?_)
  simp only [weights,Quad.dot,levels,Quad.pack,counts,mul_zero,add_zero]
  exact le_of_eq (by ac_rfl)

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
