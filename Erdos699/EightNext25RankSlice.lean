module

public import Erdos699.SevenFloorFast6
import all Erdos699.SevenFloorFast6
import all Erdos699.SevenFloorPackedSound
import all Erdos699.SevenFloorMask

/-!
# Shifted rank comparisons for long initial intervals

Each list of allowances can be checked in independent blocks. The block
offset enters both the floor terms and the cumulative tail charges.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.RankSlice
open Erdos699.Seven.Analytic
open Erdos699.Seven.Analytic.Series Erdos699.Seven.Analytic.Packed

set_option Elab.async false
set_option maxHeartbeats 2600000

variable {α : Type*} (value : α → ℕ)

def amount : List α → ℕ → ℕ
  | [], _ => 0
  | e :: _, 0 => value e
  | _ :: es, j+1 => amount es j

def packed (Q : ℕ) : List α → ℕ
  | [] => 0
  | e :: es => Q * packed Q es + value e

private theorem packed_eq (Q : ℕ) (E : List α) :
    packed value Q E = encode Q E.length (amount value E) := by
  induction E with
  | nil => simp [packed, encode]
  | cons e es ih =>
    rw [List.length_cons, enc_succ, packed, ih]
    rfl

def prefixCheck (P B : List Term) (C : List Tail) (E : List α) (s b D scale : ℕ) : Bool :=
  let n := E.length
  let Q := 2^65
  let L := Fast6.total 65 b n s 1 1 P
  let R := Fast6.total 65 b n s 1 1 B + charges Q n s 1 1 C * geom Q n + packed value Q E
  Fast6.span 65 b D 1 1 (s+n) && Fast6.valid P D && Fast6.valid B D &&
    decide (floors P (s+n) 1 < 2^64) &&
    decide (floors B (s+n) 1 + (C.map Tail.w).sum + scale < 2^64) &&
    masks 64 n L R 0 0 0

def Checked (P B : List Term) (C : List Tail) (s : ℕ) (E : List α) : Prop :=
  ∀ i < E.length, floors P (s+i) 1 ≤ floors B (s+i) 1 + costs C (s+i) 1 + amount value E i

theorem prefix_sound {P B : List Term} {C : List Tail} {E : List α} {s b D scale : ℕ}
    (he : ∀ i, amount value E i ≤ scale) (hc : prefixCheck value P B C E s b D scale = true) :
    Checked value P B C s E := by
  intro i hi
  simp only [prefixCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hz,hp⟩,hb⟩,hl⟩,hr⟩,hm⟩ := hc
  have hQ : 1 < 2^(64+1) := by decide
  have hs : ∀ i < E.length, s+i ≤ s+E.length := fun i hi => by omega
  have hL := Fast6.total_eq hQ (by decide : 0 < 1) hz hs hp
  have hR := (Fast6.total_eq hQ (by decide : 0 < 1) hz hs hb).add
    (charges_eq hQ (by decide : 0 < 1) E.length s 1 C)
  rw [enc_add] at hR
  have hR' := hR.add_right (packed value (2^(64+1)) E)
  conv_rhs at hR' => rw [packed_eq, enc_add]
  have hzero : 0 ≡ encode (2^(64+1)) E.length (fun _ => 0) [MOD (2^(64+1))^E.length] :=
    by simp [encode, Nat.ModEq]
  simp only [mul_one] at hL hR'
  have h := masks_le (d:=0) hL hR' hzero hzero
    (fun j hj => (floors_le P (hs j hj) 1).trans_lt hl)
    (fun j hj => by
      rw [Nat.add_zero]
      exact (Nat.add_le_add (Nat.add_le_add (floors_le B (hs j hj) 1) (costs_le C _ _))
        (he j)).trans_lt hr)
    (fun _ _ => Nat.two_pow_pos _) (fun _ _ => Nat.two_pow_pos _) hm hi
  simpa using h


private theorem amount_left {a b : List α} {i : ℕ} (hi : i < a.length) :
    amount value (a ++ b) i = amount value a i := by
  induction a generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem amount_right (a b : List α) (i : ℕ) :
    amount value (a ++ b) (a.length+i) = amount value b i := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_add]
    exact ih

theorem Checked.append {P B : List Term} {C : List Tail} {s t : ℕ} {a b : List α}
    (ha : Checked value P B C s a) (hl : s + a.length = t) (hb : Checked value P B C t b) :
    Checked value P B C s (a ++ b) := by
  intro i hi
  rcases lt_or_ge i a.length with h | h
  · rw [amount_left value h]
    exact ha i h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.length_append] at hi
  rw [amount_right, ← Nat.add_assoc, hl]
  exact hb j (by omega)

end Erdos699.Peaks.Eight.FourPoint.RankSlice
