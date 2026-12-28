module

public import Erdos699.EightNext25RankSlice
public import Erdos699.EightOrd0162Rank25s48Cells
public import Erdos699.SevenFloorFast6
import all Erdos699.SevenFloorFast6
import all Erdos699.SevenFloorPackedSound
import all Erdos699.SevenFloorMask
import all Erdos699.SevenFloorPrune
import all Erdos699.SevenFloorSweep

/-!
# Combining the three-pole rank with factorial estimates

Every frequency has numerator one. All the floors and cutoff costs
therefore depend only on the integer part of the argument. The initial
range uses consecutive rank vectors. The remaining comparisons have
zero rank allowance.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
open Erdos699.Seven.Analytic Floor
open Erdos699.Seven.Analytic.Series Erdos699.Seven.Analytic.Packed

set_option Elab.async false
set_option maxHeartbeats 2600000

def ones (P : List Term) := P.all fun e => e.a == 1

private theorem integer_floors {P : List Term} (hp : ones P = true) (N q : ℕ) :
    floors P N q = floors P (N/q) 1 := by
  induction P with
  | nil => rfl
  | cons e es ih =>
    simp only [ones, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hp
    change e.w * (e.a*N/(e.b*q)) + floors es N q =
      e.w * (e.a*(N/q)/(e.b*1)) + floors es (N/q) 1
    rw [ih hp.2,hp.1,one_mul,one_mul,mul_one,Nat.div_div_eq_div_mul,mul_comm q]

private theorem integer_costs (C : List Tail) {N q : ℕ} (hq : 0 < q) :
    costs C N q = costs C (N/q) 1 := by
  simp only [costs, mul_one, Nat.le_div_iff_mul_le hq]

theorem exact_band {P B : List Term} {C : List Tail} {s t : ℕ}
    (hp : ones P = true) (hb : ones B = true)
    (hw : Covered P B C 1 1 1 0 1 1 s t) : Bands.Band P B C 0 s t := by
  intro N q hq hs ht
  have hh := hw.2.2 (N/q) ((Nat.le_div_iff_mul_le hq).mpr hs)
    ((Nat.div_lt_iff_lt_mul hq).mpr ht)
  rw [integer_floors hp, integer_floors hb, integer_costs C hq, Nat.add_zero]
  simpa only [Sweep.atPoint, ite_self, Nat.add_zero, mul_one, decide_eq_true_eq] using hh

private theorem finish {P B : List Term} {C : List Tail} {v M D N q : ℕ}
    (hr : Fast6.ready P B v M D = true) (hcost : (B.map Term.w).sum ≤ (C.map Tail.w).sum)
    (hq : 0 < q) (hN : Sweep.last C*q ≤ N) :
    floors P N q ≤ floors B N q + costs C N q := by
  rw [Sweep.final_cost hN]
  simp only [Fast6.ready, Fast3.ready, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨hp,hb⟩,h₁⟩,h₂⟩,_⟩,_⟩,_⟩,_⟩ := hr
  have hl := (Bands.bound (N:=N) hq hp).1
  have hu := (Bands.bound (N:=N) hq hb).2
  rw [h₁] at hl
  rw [h₂] at hu
  exact Nat.le_of_mul_le_mul_left ((hl.trans hu).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hcost _))) hq

theorem slice_amount (E : List Cell) (j : ℕ) :
    RankSlice.amount Cell.z E j = amount E j := by
  induction E generalizing j with
  | nil => rfl
  | cons e es ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

theorem slice_bound {i : ℕ} {E : List Cell} (he : table i E = true) (j : ℕ) :
    RankSlice.amount Cell.z E j ≤ scale := by
  rw [slice_amount]
  exact amount_le he j

theorem test_of_slices {P B : List Rated} {C : List Tail} {E : List Cell}
    {v M D H : ℕ} (he : table 0 E = true)
    (hp : ones (Seven.Analytic.raw P) = true) (hb : ones (Seven.Analytic.raw B) = true)
    (hr : Fast6.ready (Seven.Analytic.raw P) (Seven.Analytic.raw B) v M D = true)
    (hcost : ((Seven.Analytic.raw B).map Term.w).sum ≤ (C.map Tail.w).sum)
    (hmax : Sweep.last C ≤ H)
    (ha : RankSlice.Checked Cell.z (Seven.Analytic.raw P) (Seven.Analytic.raw B) C 0 E)
    (hi : Bands.Band (Seven.Analytic.raw P) (Seven.Analytic.raw B) C 0 E.length H)
    (r : ℕ) : Test P B C (mult r) (10000*r) (123*r) (3600000*r) scale := by
  intro q hq
  have hq' : 0 < q := by omega
  rcases lt_or_ge (3600000*r) (E.length*q) with h | h
  · have hh := ha _ ((Nat.div_lt_iff_lt_mul hq').mpr h)
    rw [Nat.zero_add, slice_amount] at hh
    rw [← integer_floors hp, ← integer_floors hb, ← integer_costs C hq'] at hh
    refine (Nat.mul_le_mul_left (123*r) hh).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add_left (table_sound he hq') _
  apply le_trans _ (Nat.le_add_right _ _)
  apply Nat.mul_le_mul_left
  rcases lt_or_ge (3600000*r) (H*q) with h' | h'
  · simpa only [Nat.add_zero] using hi hq' h h'
  · exact finish hr hcost hq' ((Nat.mul_le_mul_right _ hmax).trans h')

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
