module

public import Erdos699.EightTopTable
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.List

/-! # Checking a single modular Bézout identity on the highest coefficients -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TopPair
open Finset
set_option Elab.async false
set_option maxHeartbeats 1200000

def entry (k : ℕ) (F : Table) (j : ℕ) := (F.getD (k-j) []).getD j 0

def piece (k : ℕ) (F : Table) (i j : ℕ) : ℕ :=
  if i ≤ j ∧ j-i ≤ k then entry k F (j-i) else 0

def tally (k : ℕ) (F G : Table) (a b : List ℕ) (j : ℕ) : ℕ :=
  ((List.range k).map fun i =>
    (a.getD i 0) * piece k F i j + (b.getD i 0) * piece k G i j).sum

def checkPrime (k p : ℕ) (F G : Table) (a b : List ℕ) : Bool :=
  decide (entry k F k % p ≠ 0) && (List.range (2*k)).all fun j =>
    decide (tally k F G a b j % p = if j = 0 then 1 else 0)

private theorem listSum (f : ℕ → ℕ) (s : ℕ) :
    ((List.range s).map f).sum = ∑ i : Fin s, f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction s with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, sum_range_succ]

private theorem piece_cast (p k : ℕ) (F : Table) (i : Fin k) (j : ℕ) :
    (piece k F i.val j : ZMod p) = term (topRow k p F) i j := by
  unfold piece term
  split
  next h =>
    rw [topRow, coeff_polyTable]
    rfl
  next h =>
    rw [Nat.cast_zero]

theorem checkPrime_sound {k p : ℕ} {F G : Table} {a b : List ℕ}
    (h : checkPrime k p F G a b = true) :
    PrimePair (topRow k p F) (topRow k p G) := by
  simp only [checkPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨?_, fun i => (a.getD i.val 0 : ZMod p), fun i => (b.getD i.val 0 : ZMod p), ?_⟩
  · rw [topRow, coeff_polyTable, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h' => h.1 (Nat.mod_eq_zero_of_dvd h')
  intro j hj
  have hh := congrArg (fun z : ℕ => (z : ZMod p)) (h.2 j hj)
  simp only [ZMod.natCast_mod, tally, listSum, Nat.cast_sum, Nat.cast_add, Nat.cast_mul,
    piece_cast, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero] at hh
  exact hh

end Erdos699.Peaks.Eight.Quint.TopPair
