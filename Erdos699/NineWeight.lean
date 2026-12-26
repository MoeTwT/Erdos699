module

public import Erdos699.NineJointCapacity
public import Erdos699.NineRamp

/-!
# Linear constraints in column nine

The four coordinates are indexed by 2, 3, 5 and 7, in that order.
The truncation bounds use the lower exponent, one below the ceiling.
We charge one unit per coordinate, even when the ceiling is zero.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine
open Finset Slots

structure Quad where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq, Repr

namespace Quad

def pack (f : ℕ → ℕ) : Quad := ⟨f 2, f 3, f 5, f 7⟩

def map (f : ℕ → ℕ) (A : Quad) : Quad := ⟨f A.a, f A.b, f A.c, f A.d⟩

def dot (U V : Quad) : ℕ := U.a * V.a + U.b * V.b + U.c * V.c + U.d * V.d

def sum (U : Quad) : ℕ := U.a + U.b + U.c + U.d

def LE (U V : Quad) := U.a ≤ V.a ∧ U.b ≤ V.b ∧ U.c ≤ V.c ∧ U.d ≤ V.d

instance (U V : Quad) : Decidable (U.LE V) := by unfold LE; infer_instance

theorem dot_mono {U V : Quad} (m : Quad) (h : U.LE V) : m.dot U ≤ m.dot V := by
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h.1)
    (Nat.mul_le_mul_left _ h.2.1)) (Nat.mul_le_mul_left _ h.2.2.1)) (Nat.mul_le_mul_left _ h.2.2.2)

theorem pack_dot (m f : ℕ → ℕ) :
    (∑ p ∈ indices 9, m p * f p) = (pack m).dot (pack f) := by
  rw [show indices 9 = {2,3,5,7} by decide +kernel]
  simp [pack, dot, Nat.add_assoc]

end Quad

set_option exponentiation.threshold 1000000000

abbrev levels (n : ℕ) : Quad := Quad.pack (low 9 1000000 n)

theorem levels_max {n : ℕ} (hn : 9 ≤ n) :
    (levels n).LE ⟨999999,999999,999999,999999⟩ := by
  have h (p : ℕ) : low 9 1000000 n p ≤ 999999 :=
    Nat.sub_le_sub_right (level_max hn 1000000 p) 1
  exact ⟨h 2,h 3,h 5,h 7⟩

private theorem exponent_le {n H d D B Z : ℕ} (hn : 2^H ≤ n) (hn' : 1 < n)
    (hw : n^(D*d) ≤ (2^B)^d * n^Z) : H*(D*d) ≤ B*d + H*Z := by
  by_contra! hg
  have hz : Z < D*d := by
    by_contra! h
    exact Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_left H h) (Nat.le_add_left _ _)) hg
  have hgap : B*d < H*(D*d-Z) := by rw [Nat.mul_sub]; omega
  have hlt : (2^B)^d < n^(D*d-Z) := by
    rw [← pow_mul]
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hgap).trans_le
      (by rw [pow_mul]; exact Nat.pow_le_pow_left hn _)
  have h' := Nat.mul_lt_mul_of_pos_right hlt (pow_pos (by omega : 0 < n) Z)
  rw [← pow_add, Nat.sub_add_cancel hz.le] at h'
  exact (not_le_of_gt h') hw

theorem weight_lower {n D B : ℕ} {pos m : ℕ → ℕ}
    (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n)
    (hw : n^D ≤ 2^B * ∏ p ∈ indices 9, top n 9 p ^ m (pos p)) :
    let w := (Quad.pack pos).map m
    D*1000000 ≤ w.dot (levels n) + w.sum + B/100 := by
  let f := fun p => m (pos p)
  let U := fun p => low 9 1000000 n p + 1
  have hn' : 1 < n := lt_of_lt_of_le (by decide) hn9
  have hu : (∏ p ∈ indices 9, top n 9 p ^ f p)^1000000 ≤
      n^(∑ p ∈ indices 9, f p * U p) := by
    rw [← prod_pow, ← prod_pow_eq_pow_sum]
    apply prod_le_prod
    intro p _
    rw [← pow_mul, Nat.mul_comm (f p), pow_mul, Nat.mul_comm (f p), pow_mul]
    apply Nat.pow_le_pow_left
    apply (Nat.le_pow_clog hn' _).trans
    apply Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn')
    change levelAt 9 1000000 n p ≤ levelAt 9 1000000 n p - 1 + 1
    clear hn
    omega
  have he := exponent_le (d:=1000000) (D:=D) (B:=B) hn hn' (Z:=∑ p ∈ indices 9, f p * U p)
    (by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hw _).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hu))
  clear hn
  rw [Quad.pack_dot] at he
  have heq : (Quad.pack f).dot (Quad.pack U) =
      ((Quad.pack pos).map m).dot (levels n) + ((Quad.pack pos).map m).sum := by
    simp only [Quad.pack, Quad.dot, Quad.map, Quad.sum, levels, U, f, Nat.mul_add, Nat.mul_one]
    omega
  rw [heq] at he
  dsimp only
  omega

end Erdos699.Peaks.Nine
