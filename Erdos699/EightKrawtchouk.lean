module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Integer Krawtchouk recurrence on the residue triangle

The r-th term is r! times the coefficient of T^r in
(1 + x T)^j (1 + y T)^k. We use only the recurrence.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Krawtchouk
set_option maxHeartbeats 1200000

def seq (A B C N : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => A
  | t+2 => (A - B*(t+1)) * seq A B C N (t+1) +
      C*(t+1)*(N-t) * seq A B C N t

theorem recur (A B C N : ℤ) (t : ℕ) :
    seq A B C N (t+2) = (A - B*(t+1)) * seq A B C N (t+1) +
      C*(t+1)*(N-t) * seq A B C N t := by rw [seq]

private theorem shift (A B C N x : ℤ) (hx : C = x*(B-x)) (t : ℕ) :
    seq (A+x) B C (N+1) (t+1) = seq A B C N (t+1) + x*(t+1)*seq A B C N t := by
  induction t using Nat.twoStepInduction with
  | zero => simp [seq]
  | one => subst C; simp only [seq]; push_cast; ring
  | more t h0 h1 =>
    rw [recur _ _ _ _ (t+1), h1, h0, recur A B C N (t+1), recur A B C N t]
    subst C
    push_cast
    ring

def K (x y : ℤ) (j k : ℕ) := seq (x*j+y*k) (x+y) (x*y) (j+k)

theorem triangle (x y : ℤ) {j k l : ℕ} (h : j+k < l) : K x y j k l = 0 := by
  induction j generalizing l with
  | zero =>
    induction k generalizing l with
    | zero =>
      cases l with
      | zero => omega
      | succ l =>
        simp only [K, Nat.cast_zero, mul_zero, add_zero]
        clear h
        induction l using Nat.twoStepInduction with
        | zero => simp [seq]
        | one => simp [seq]
        | more i hz hz' => rw [recur _ _ _ _ (i+1), hz, hz']; ring
    | succ k ih =>
      obtain _|l := l
      · omega
      unfold K
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, ← add_assoc,
        shift _ _ _ _ y (by ring)]
      rw [show seq _ _ _ _ (l+1) = 0 from ih (by omega : 0+k < l+1),
        show seq _ _ _ _ l = 0 from ih (by omega : 0+k < l)]
      ring
  | succ j ih =>
    obtain _|l := l
    · omega
    unfold K
    rw [Nat.cast_succ, mul_add, mul_one, add_right_comm (x*j) x,
      add_right_comm (j:ℤ) 1, shift _ _ _ _ x (by ring)]
    rw [show seq _ _ _ _ (l+1) = 0 from ih (by omega : j+k < l+1),
      show seq _ _ _ _ l = 0 from ih (by omega : j+k < l)]
    ring

private theorem seq_congr {q A T N U : ℤ} (B C : ℤ)
    (ha : A ≡ T [ZMOD q]) (hn : N ≡ U [ZMOD q]) (l : ℕ) :
    seq A B C N l ≡ seq T B C U l [ZMOD q] := by
  induction l using Nat.twoStepInduction with
  | zero => rw [seq,seq]
  | one => rw [seq,seq]; exact ha
  | more l h0 h1 =>
    rw [recur, recur]
    exact ((ha.sub (Int.ModEq.refl _)).mul h1).add
      (((hn.sub (Int.ModEq.refl _)).mul_left _).mul h0)

theorem residue_dvd (x y : ℤ) {j k s t l q : ℕ} (h : s+t < l)
    (hj : s ≡ j [MOD q]) (hk : t ≡ k [MOD q]) : q ∣ (K x y j k l).natAbs := by
  have h1 := Int.natCast_modEq_iff.mpr hj
  have h2 := Int.natCast_modEq_iff.mpr hk
  have hh : K x y s t l ≡ K x y j k l [ZMOD (q:ℤ)] :=
    seq_congr _ _ ((h1.mul_left x).add (h2.mul_left y)) (h1.add h2) _
  rw [triangle x y h] at hh
  exact Int.natAbs_dvd_natAbs.mpr (Int.modEq_zero_iff_dvd.mp hh.symm)

theorem adjacent (A B C N : ℤ) (hc : C ≠ 0) (l : ℕ) (hl : (l:ℤ) ≤ N)
    (h : seq A B C N l = 0) (h' : seq A B C N (l+1) = 0) : False := by
  induction l with
  | zero => simp [seq] at h
  | succ l ih =>
    rw [recur, h, mul_zero, zero_add] at h'
    have h1 : (l:ℤ)+1 ≠ 0 := by omega
    have h2 : N-(l:ℤ) ≠ 0 := by omega
    exact ih (by omega) ((mul_eq_zero.mp h').resolve_left (mul_ne_zero (mul_ne_zero hc h1) h2)) h

end Erdos699.Peaks.Eight.Krawtchouk
