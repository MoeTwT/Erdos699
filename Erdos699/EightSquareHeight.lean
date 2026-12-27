module

public import Erdos699.EightSquareGain
public import Erdos699.EightCyclicArch
import Mathlib.Tactic

/-!
# Comparing the three square factors to the row height

The two signs exchange the weights of the two ends. The factor at the
middle contributes with weight 150 for either sign.
-/

@[expose] public section
noncomputable section
namespace Erdos699.CyclicEight.Squares
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

theorem height (global : Global Shape.Local) (short : Bool) {z : ℤ} {n a b d U V W : ℕ}
    (hlarge : 2^100000000 ≤ n) (hn : 2 < n) (hz : z.natAbs = n-1)
    (hzW : (z - Shape.ε short).natAbs = n-2)
    (hzU : (z - Shape.ε (!short)).natAbs = n)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d)
    (hU : 3^b * U^2 ∣ n) (hV : 7^d * V^2 ∣ n-1) (hW : 2^a * W^2 ∣ n-2) :
    (if short then (100:ℝ) else 40) * (a*log 2 + log W) +
    (if short then (40:ℝ) else 100) * (b*log 3 + log U) +
    100*d*log 7 + 150*log V ≤ 200*log n + 1000 := by
  have harch := arch_height hlarge
  clear hlarge
  have hs := ((((HasPrimeSum.factorization W).add
    (HasPrimeSum.single Nat.prime_two ((a:ℝ)-1))).const_mul (rate short)).add
    (((HasPrimeSum.factorization U).add
      (HasPrimeSum.single Nat.prime_three ((b:ℝ)-3))).const_mul (rate (!short)))).add
      ((HasPrimeSum.factorization V).add (((HasPrimeSum.single (by decide : Nat.Prime 7) d).sub
        (HasPrimeSum.factorization (n-1))).const_mul (2/3)))
  have hi : (9:ℝ) ≤ 2/3 * log n + 1 := by linarith only [harch.1]
  have h := frame global (z:=z) (by omega) hs hi (by rw [hz]; exact harch.2)
    (fun p => gain p short hn hz hzW hzU ha hb hd hU hV hW)
  have hlog : log ((n-1 : ℕ):ℝ) ≤ log n :=
    log_le_log (by exact_mod_cast show 0 < n-1 by omega) (by exact_mod_cast Nat.sub_le n 1)
  cases short <;> simp only [rate, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false,
    ite_true, Nat.cast_ofNat] at h ⊢ <;>
    linarith only [h,hlog,Real.log_two_lt_d9,Real.log_three_lt_d9]

theorem signs (global : Global Shape.Local) {n a b d U V W : ℕ}
    (hlarge : 2^100000000 ≤ n) (hn : 2 < n)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d)
    (hU : 3^b * U^2 ∣ n) (hV : 7^d * V^2 ∣ n-1) (hW : 2^a * W^2 ∣ n-2) :
    (40*(a*log 2 + log W) + 100*(b*log 3 + log U) +
        100*d*log 7 + 150*log V ≤ 200*log n + 1000) ∧
    (100*(a*log 2 + log W) + 40*(b*log 3 + log U) +
        100*d*log 7 + 150*log V ≤ 200*log n + 1000) := by
  constructor
  · exact height global false (z:=1-(n:ℤ)) hlarge hn (by clear hlarge; omega) (by clear hlarge; simp [Shape.ε]; omega)
      (by simp [Shape.ε]) ha hb hd hU hV hW
  · exact height global true (z:=(n:ℤ)-1) hlarge hn (by clear hlarge; omega) (by clear hlarge; simp [Shape.ε]; omega)
      (by simp [Shape.ε]) ha hb hd hU hV hW

theorem log_lower {k n : ℕ} (hk : 100000000 ≤ k) (hn : 2^k ≤ n) :
    (50000000:ℝ) ≤ log n := by
  have hreal : (2:ℝ)^k ≤ n := by exact_mod_cast hn
  have h := log_le_log (by positivity) hreal
  rw [log_pow] at h
  have hl : (100000000:ℝ) ≤ k := by exact_mod_cast hk
  have lt : (1/2:ℝ) ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  linarith only [h, mul_le_mul hl lt (by norm_num) (Nat.cast_nonneg _)]

private theorem lower_shift {n k : ℕ} (hn : 4 ≤ n) (hk : k ≤ 2) :
    log n - 1 ≤ log ((n-k : ℕ):ℝ) := by
  have hp : (0:ℝ) < ((n-k : ℕ):ℝ) := by exact_mod_cast show 0 < n-k by omega
  have h : (n:ℝ) ≤ 2*((n-k : ℕ):ℝ) := by exact_mod_cast show n ≤ 2*(n-k) by omega
  have he := log_le_log (by exact_mod_cast show 0 < n by omega) h
  rw [Real.log_mul (by norm_num) hp.ne'] at he
  linarith only [he,Real.log_two_lt_d9]

private theorem decomp {n p k r R : ℕ} (hn : 0 < n) (hp : 0 < p)
    (he : p^k * R^2 * r = n) :
    (k:ℝ)*log p + 2*log R + log r = log n := by
  have hr : 0 < r := Nat.pos_of_mul_pos_left (show 0 < p^k * R^2 * r by omega)
  have hR : 0 < R := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
  rw [← he]
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, Nat.cast_ofNat]

/-- Any square decomposition of the three cofactors satisfies both lower bounds.
The final error is less than one part in ten thousand of the logarithmic height. -/
theorem residual (global : Global Shape.Local) {n a b d U V W u v w : ℕ}
    (hlarge : 2^100000000 ≤ n) (hn : 4 ≤ n)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d)
    (hU : 3^b * U^2 * u = n) (hV : 7^d * V^2 * v = n-1) (hW : 2^a * W^2 * w = n-2) :
    (20*(a*log 2) + 50*(b*log 3) + 25*(d*log 7) ≤
      (55001/1000:ℝ)*log n + 50*log u + 75*log v + 20*log w) ∧
    (50*(a*log 2) + 20*(b*log 3) + 25*(d*log 7) ≤
      (55001/1000:ℝ)*log n + 20*log u + 75*log v + 50*log w) := by
  obtain ⟨h₁,h₂⟩ := signs global hlarge (by clear hlarge; omega) ha hb hd ⟨u, hU.symm⟩
    ⟨v, hV.symm⟩ ⟨w, hW.symm⟩
  have hl := log_lower le_rfl hlarge
  clear hlarge
  have he₀ := decomp (by omega) (by decide) hU
  have he₁ := decomp (by omega) (by decide) hV
  have he₂ := decomp (by omega) (by decide) hW
  norm_num only [Nat.cast_ofNat] at he₀ he₁ he₂
  have ht₁ := lower_shift hn (by decide : 1 ≤ 2)
  have ht₂ := lower_shift hn (by decide : 2 ≤ 2)
  constructor
  · linarith only [hl,h₁,he₀,he₁,he₂,ht₁,ht₂]
  · linarith only [hl,h₂,he₀,he₁,he₂,ht₁,ht₂]

end Erdos699.CyclicEight.Squares
