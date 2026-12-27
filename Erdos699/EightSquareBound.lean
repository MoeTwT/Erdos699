module

public import Erdos699.EightSquareHeight
public import Erdos699.EightSquareSupport
public import Erdos699.NineJoint
import Mathlib.Tactic

/-!
# From the three local gains to a restriction on every square divisor

The input is a disjunction of lower bounds on the three normalized
prime powers. The middle sign is chosen only after this disjunction.
-/

@[expose] public section
noncomputable section
namespace Erdos699.CyclicEight.Squares
open Real OAI.NumberTheory.Beal.Cyclic Erdos699.Peaks.Slots Erdos699.Peaks.Nine
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 1000000000

private theorem level_log {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    (low 9 1000000 n p : ℝ) * log n ≤ 1000000*((depth n 9 p:ℝ)*log p) := by
  have hr : (n:ℝ) ^ low 9 1000000 n p ≤ ((p:ℝ)^depth n 9 p)^1000000 := by
    exact_mod_cast show n ^ low 9 1000000 n p ≤ (p ^ depth n 9 p)^1000000 from
      low_pow 9 1000000 n hp
  have h := log_le_log (by positivity) hr
  rw [log_pow, log_pow, log_pow] at h
  exact_mod_cast h

private theorem level_weight {n i j : ℕ} (hn : 4 ≤ n)
    (ht : 68000000 ≤ i*low 9 1000000 n 2 + j*low 9 1000000 n 3 + 25*low 9 1000000 n 7) :
    68 * log n ≤ (i:ℝ) * (depth n 9 2 * log 2) + (j:ℝ) * (depth n 9 3 * log 3) +
        25 * (depth n 9 7 * log 7) := by
  have hn0 : 0 < n := by omega
  have h₁ := mul_le_mul_of_nonneg_left (level_log hn0 Nat.prime_two.pos) (Nat.cast_nonneg (α:=ℝ) i)
  have h₂ := mul_le_mul_of_nonneg_left (level_log hn0 Nat.prime_three.pos) (Nat.cast_nonneg (α:=ℝ) j)
  have h₃ := level_log hn0 (by decide : 0 < 7)
  have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast show 1 ≤ n by omega)
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr ht) hlog
  push_cast at h h₁ h₂ h₃
  linarith only [h,h₁,h₂,h₃]

private theorem finish {n R u v w : ℕ} (hl : (50000000:ℝ) ≤ log n)
    (hn : 4 ≤ n) (hR : 0 < R) (hu : Squarefree u) (hv : Squarefree v) (hw : Squarefree w)
    (hs : u*v*w ∣ 42^3 * R)
    (ht : 68 * log n ≤ (55001/1000:ℝ)*log n + 75*(log u + log v + log w)) :
    n^17 < R^100 := by
  have hnu := Nat.pos_of_ne_zero hu.ne_zero
  have hnv := Nat.pos_of_ne_zero hv.ne_zero
  have hnw := Nat.pos_of_ne_zero hw.ne_zero
  have hs' : (u:ℝ)*v*w ≤ (42:ℝ)^3 * R := by
    exact_mod_cast Nat.le_of_dvd (by positivity : 0 < 42^3 * R) hs
  have hh := log_le_log (by positivity) hs'
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow] at hh
  have h42 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 42)
  have hn0 : 0 < n := by omega
  suffices (n:ℝ)^17 < (R:ℝ)^100 by exact_mod_cast this
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_pow]
  push_cast at hh ⊢
  linarith only [hh,ht,hl,h42]

theorem bound (global : Global Shape.Local) {n T R : ℕ}
    (hlarge : 2^100000000 ≤ n) (hn : 4 ≤ n)
    (ha : 3 ≤ depth n 9 2 ∧ top n 9 2 ∣ n-2)
    (hb : 3 ≤ depth n 9 3 ∧ top n 9 3 ∣ n)
    (hd : 3 ≤ depth n 9 7 ∧ top n 9 7 ∣ n-1)
    (ht : 68000000 ≤ 20*low 9 1000000 n 2 + 50*low 9 1000000 n 3 + 25*low 9 1000000 n 7 ∨
        68000000 ≤ 50*low 9 1000000 n 2 + 20*low 9 1000000 n 3 + 25*low 9 1000000 n 7)
    (he : n*(n-1)*(n-2) = T^2 * R) :
    n^17 < R^100 := by
  obtain ⟨U,V,W,u,v,w,eu,ev,ew,hu,hv,hw,hs⟩ :=
    support (by clear hlarge; omega) ha.2 hb.2 hd.2 he
  obtain ⟨h₁,h₂⟩ := residual global hlarge hn ha.1 hb.1 hd.1 eu ev ew
  have hl := log_lower le_rfl hlarge
  clear hlarge
  have hR : 0 < R := Nat.pos_of_mul_pos_left (show 0 < T^2 * R by
    rw [← he]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  apply finish hl hn hR hu hv hw hs
  have h₀ : 0 ≤ log u := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hu.ne_zero)
  have h₃ : 0 ≤ log w := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hw.ne_zero)
  rcases ht with h|h
  · have hlow := level_weight hn h
    push_cast at hlow
    linarith only [hlow,h₁,h₀,h₃]
  · have hlow := level_weight hn h
    push_cast at hlow
    linarith only [hlow,h₂,h₀,h₃]

end Erdos699.CyclicEight.Squares
