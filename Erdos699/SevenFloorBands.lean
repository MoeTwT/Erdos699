module

public import Erdos699.SevenFloorPackedSound
import all Erdos699.SevenFloorPackedSound
import all Erdos699.SevenFloorSweep

/-!
# Coarse estimates between two cutoffs

In a block we evaluate the increasing positive sum at the right end
and the negative terms and the cutoff charges at the left end. Each
comparison controls the full interval of rational arguments between them.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic.Bands
open Packed Series Sweep

set_option maxHeartbeats 1500000

def check (P B : List Term) (C : List Tail) (a w u s t : ℕ) : Bool :=
  let n := t-s
  let Q := 2^(w+1)
  let H := 2^w
  let g := geom Q n
  let L := (weights Q n (s+1) u 1 P + a) * g
  let R := (weights Q n s u 1 B + charges Q n s u 1 C) * g
  decide (0 < u) && decide (floors P (t*u) 1 + a < H) &&
    decide (floors B (t*u) 1 + (C.map Tail.w).sum < H) &&
    masks w n L R 0 0 0

def Band (P B : List Term) (C : List Tail) (a l h : ℕ) : Prop :=
  ∀ ⦃N q : ℕ⦄, 0 < q → l*q ≤ N → N < h*q →
    floors P N q + a ≤ floors B N q + costs C N q

theorem join {P B : List Term} {C : List Tail} {a l m h : ℕ}
    (hl : Band P B C a l m) (hr : Band P B C a m h) : Band P B C a l h := by
  intro N q hq h1 h2
  rcases lt_or_ge N (m*q) with he | he
  · exact hl hq h1 he
  · exact hr hq he h2

theorem endpoints {P B : List Term} {C : List Tail} {a w u s t : ℕ}
    (h : check P B C a w u s t = true) :
    ∀ i : ℕ, s ≤ i → i < t →
      floors P ((i+1)*u) 1 + a ≤ floors B (i*u) 1 + costs C (i*u) 1 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hu, hP⟩, hB⟩, hm⟩ := h
  intro m hs ht
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hs
  let n := t-s
  have hn : i < n := by unfold n; omega
  have hQ : 1 < 2^(w+1) := Nat.one_lt_two_pow (by omega)
  have hL := (weights_eq hQ n (s+1) u 1 P).add_right (a * geom (2^(w+1)) n)
  rw [← add_mul, enc_const hQ n a, enc_add] at hL
  have hR := (weights_eq hQ n s u 1 B).add (charges_eq hQ hu n s 1 C)
  rw [← add_mul, enc_add] at hR
  have hz : 0 ≡ encode (2^(w+1)) n (fun _ => 0) [MOD (2^(w+1))^n] := by
    simp [encode, Nat.ModEq]
  have hle (j : ℕ) (hj : j < n) : (s+1+j)*u ≤ t*u :=
    Nat.mul_le_mul_right _ (by unfold n at hj; omega)
  have hw := masks_le (d:=0) hL hR hz hz
    (fun j hj => (Nat.add_le_add_right (floors_le P (hle j hj) 1) a).trans_lt hP)
    (fun j hj => by
      rw [Nat.add_zero]
      exact (Nat.add_le_add (floors_le B (Nat.mul_le_mul_right u
        (by unfold n at hj; omega : s+j ≤ t)) 1) (costs_le C _ _)).trans_lt hB)
    (fun _ _ => Nat.two_pow_pos _) (fun _ _ => Nat.two_pow_pos _) hm hn
  simp only [ite_self, Nat.add_zero] at hw
  rw [show s+i+1 = s+1+i by omega]
  exact hw

end Erdos699.Seven.Analytic.Bands
