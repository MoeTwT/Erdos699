module

public import Erdos699.EightSigned

/-!
# Symmetry of a triangular coefficient table

Peel a row and a column from the table. Comparing these two lists after
padding by zeros allows the remaining rows to have different lengths.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Symmetric
open Erdos699.Seven.Jet.Pack

private def rowVal (r : List ℕ) (b : ℕ) : ℕ :=
  r.foldr (fun c x => b*x + c) 0

private theorem row_cons (r : List ℕ) (b : ℕ) :
    rowVal r b = r.headD 0 + b * rowVal r.tail b := by
  cases r <;> simp [rowVal, Nat.add_comm]

private theorem peel (L : Signed.Table) (a b : ℕ) :
    horner L a b = rowVal (L.map (fun r => r.headD 0)) a +
      b * horner (L.map List.tail) a b := by
  induction L with
  | nil => simp [horner, rowVal]
  | cons r L ih =>
    change a * horner L a b + rowVal r b =
      (a * rowVal (L.map (fun r => r.headD 0)) a + r.headD 0) +
        b * (a * horner (L.map List.tail) a b + rowVal r.tail b)
    rw [ih, row_cons r]
    ring

private theorem pad (r : List ℕ) (n b : ℕ) :
    rowVal (r ++ List.replicate n 0) b = rowVal r b := by
  have aux : rowVal (List.replicate n 0) b = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      change b * rowVal (List.replicate n 0) b + 0 = 0
      rw [ih, Nat.mul_zero]
  simp only [rowVal, List.foldr_append] at aux ⊢
  rw [aux]

def test : ℕ → Signed.Table → Bool
  | 0, _ => true
  | _+1, [] => true
  | n+1, r :: L =>
    let v := L.map (fun q => q.headD 0)
    decide (r.tail ++ List.replicate v.length 0 = v ++ List.replicate r.tail.length 0) &&
      test n (L.map List.tail)

private theorem sound {n : ℕ} {L : Signed.Table} (hn : L.length ≤ n)
    (h : test n L = true) (a b : ℕ) : horner L a b = horner L b a := by
  induction n generalizing L with
  | zero =>
    have hl : L = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    rw [hl]
    rfl
  | succ n ih =>
    cases L with
    | nil => rfl
    | cons r L =>
      simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
      have he (x : ℕ) : rowVal r.tail x = rowVal (L.map (fun q => q.headD 0)) x := by
        have hh := congrArg (fun u => rowVal u x) h.1
        simpa only [pad] using hh
      have hh := ih (L := L.map List.tail) (by simpa using hn) h.2
      change a * horner L a b + rowVal r b = b * horner L b a + rowVal r a
      rw [peel L a b, peel L b a, hh, row_cons r b, row_cons r a, he, he]
      ring

theorem swap {L : Signed.Table} (h : test L.length L = true) (a b : ℕ) :
    horner L a b = horner L b a :=
  sound (Nat.le_refl _) h a b

end Erdos699.Peaks.Eight.Symmetric
