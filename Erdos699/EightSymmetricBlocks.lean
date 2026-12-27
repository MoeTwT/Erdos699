module

public import Erdos699.EightSymmetricHorner
public import Erdos699.EightEarlyBezout

/-!
# Bounded checks for symmetric tables and homogeneous terms

The symmetry test can restart from any principal submatrix. At the
nonvanishing stage, multiplication by a power of two is a shift.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Symmetric
open Erdos699.Seven.Jet Homogeneous

def strip (L : Signed.Table) (u : ℕ) : Signed.Table :=
  (L.drop u).map (fun r => r.drop u)

private theorem step (L : Signed.Table) (u : ℕ) :
    ((strip L u).tail.map List.tail) = strip L (u+1) := by
  unfold strip
  rw [← List.drop_one, ← List.map_drop, List.drop_drop, List.map_map]
  congr 1
  funext r
  simp only [Function.comp_apply, ← List.drop_one, List.drop_drop]

theorem join {L : Signed.Table} {u k n : ℕ}
    (thisBlock : test k (strip L u) = true)
    (later : test n (strip L (u+k)) = true) : test (k+n) (strip L u) = true := by
  induction k generalizing u with
  | zero => simpa using later
  | succ k ih =>
    rw [Nat.succ_add]
    have hs := step L u
    cases he : strip L u with
    | nil => rfl
    | cons r T =>
      rw [he] at thisBlock hs
      simp only [test, Bool.and_eq_true] at thisBlock ⊢
      refine ⟨thisBlock.1, ?_⟩
      change T.map List.tail = strip L (u+1) at hs
      rw [hs]
      apply ih (u:=u+1)
      · rw [← hs]
        exact thisBlock.2
      · rwa [show u+1+k = u+k.succ by omega]

theorem start {L : Signed.Table} {n : ℕ}
    (hn : L.length = n) (h : test n (strip L 0) = true) : test L.length L = true := by
  rw [hn]
  simpa [strip] using h

def shifts (T : Terms) (h : ℕ) : ℕ :=
  (T.map (fun a => a.c <<< (h*a.i))).sum

theorem val_shifts (F : Form) (h : ℕ) :
    F.val (2^h) 1 = (shifts F.l h : ℤ) - shifts F.r h := by
  simp only [Form.val, shifts, value, eval, Nat.add_sub_cancel, one_pow, Nat.mul_one,
    Nat.shiftLeft_eq, pow_mul]

end Erdos699.Peaks.Eight.Symmetric
