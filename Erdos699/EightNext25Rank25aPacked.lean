module

public import Erdos699.EightNext25Rank25aCells
public import Erdos699.SevenFloorFast6
import all Erdos699.SevenFloorFast6
import all Erdos699.SevenFloorPackedSound
import all Erdos699.SevenFloorMask
import all Erdos699.SevenFloorPrune
import all Erdos699.SevenFloorSweep

/-!
# Combining the three-pole rank with factorial estimates

Every frequency has numerator one. All the floors and cutoff costs
therefore depend only on the integer part of the argument. The first
range uses one packed rank vector and the remaining comparisons have
zero rank allowance.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25aFloor
open Erdos699.Seven.Analytic Floor
open Erdos699.Seven.Analytic.Series Erdos699.Seven.Analytic.Packed

set_option Elab.async false
set_option maxHeartbeats 2600000

def packed (Q : ℕ) : List Cell → ℕ
  | [] => 0
  | e :: es => Q * packed Q es + e.z

private theorem packed_eq (Q : ℕ) (E : List Cell) :
    packed Q E = encode Q E.length (amount E) := by
  induction E with
  | nil => simp [packed, encode]
  | cons e es ih =>
    rw [List.length_cons, enc_succ, packed, ih]
    rfl

def prefixCheck (P B : List Term) (C : List Tail) (E : List Cell) (b D : ℕ) : Bool :=
  let n := E.length
  let Q := 2^65
  let L := Fast6.total 65 b n 0 1 1 P
  let R := Fast6.total 65 b n 0 1 1 B + charges Q n 0 1 1 C * geom Q n + packed Q E
  Fast6.span 65 b D 1 1 n && Fast6.valid P D && Fast6.valid B D &&
    decide (floors P n 1 < 2^64) &&
    decide (floors B n 1 + (C.map Tail.w).sum + scale < 2^64) &&
    masks 64 n L R 0 0 0

private theorem prefix_sound {P B : List Term} {C : List Tail} {E : List Cell} {b D i : ℕ}
    (he : table 0 E = true) (hc : prefixCheck P B C E b D = true) (hi : i < E.length) :
    floors P i 1 ≤ floors B i 1 + costs C i 1 + amount E i := by
  simp only [prefixCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hz,hp⟩,hb⟩,hl⟩,hr⟩,hm⟩ := hc
  have hQ : 1 < 2^(64+1) := by decide
  have hs : ∀ i < E.length, 0+i ≤ E.length := fun i hi => by omega
  have hL := Fast6.total_eq hQ (by decide : 0 < 1) hz hs hp
  have hR := (Fast6.total_eq hQ (by decide : 0 < 1) hz hs hb).add
    (charges_eq hQ (by decide : 0 < 1) E.length 0 1 C)
  rw [enc_add] at hR
  have hR' := hR.add_right (packed (2^(64+1)) E)
  conv_rhs at hR' => rw [packed_eq, enc_add]
  have hzero : 0 ≡ encode (2^(64+1)) E.length (fun _ => 0) [MOD (2^(64+1))^E.length] :=
    by simp [encode, Nat.ModEq]
  simp only [zero_add, mul_one] at hL hR'
  have h := masks_le (d:=0) hL hR' hzero hzero
    (fun j hj => (floors_le P hj.le 1).trans_lt hl)
    (fun j hj => by
      rw [Nat.add_zero]
      exact (Nat.add_le_add (Nat.add_le_add (floors_le B hj.le 1) (costs_le C _ _))
        (amount_le he j)).trans_lt hr)
    (fun _ _ => Nat.two_pow_pos _) (fun _ _ => Nat.two_pow_pos _) hm hi
  simpa using h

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

theorem test_of_bands {P B : List Rated} {C : List Tail} {E : List Cell}
    {v M b D H : ℕ} (he : table 0 E = true)
    (hp : ones (Seven.Analytic.raw P) = true) (hb : ones (Seven.Analytic.raw B) = true)
    (hr : Fast6.ready (Seven.Analytic.raw P) (Seven.Analytic.raw B) v M D = true)
    (hcost : ((Seven.Analytic.raw B).map Term.w).sum ≤ (C.map Tail.w).sum)
    (hmax : Sweep.last C ≤ H)
    (ha : prefixCheck (Seven.Analytic.raw P) (Seven.Analytic.raw B) C E b D = true)
    (hi : Bands.Band (Seven.Analytic.raw P) (Seven.Analytic.raw B) C 0 E.length H)
    (r : ℕ) : Test P B C (mult r) (10000*r) (125*r) (2400000*r) scale := by
  intro q hq
  have hq' : 0 < q := by omega
  rcases lt_or_ge (2400000*r) (E.length*q) with h | h
  · have hh := prefix_sound he ha ((Nat.div_lt_iff_lt_mul hq').mpr h)
    rw [← integer_floors hp, ← integer_floors hb, ← integer_costs C hq'] at hh
    refine (Nat.mul_le_mul_left (125*r) hh).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add_left (table_sound he hq') _
  apply le_trans _ (Nat.le_add_right _ _)
  apply Nat.mul_le_mul_left
  rcases lt_or_ge (2400000*r) (H*q) with h' | h'
  · simpa only [Nat.add_zero] using hi hq' h h'
  · exact finish hr hcost hq' ((Nat.mul_le_mul_right _ hmax).trans h')

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25aFloor
