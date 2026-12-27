module

public import Erdos699.EightCyclicFrame
public import Erdos699.EightCyclicInactive
public import Erdos699.EightCyclicActive
public import Erdos699.EightCyclicArch

/-!
# Summing the local gains and charging every residual prime
-/

@[expose] public section
noncomputable section
namespace Erdos699.CyclicEight
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

set_option maxHeartbeats 1300000
set_option exponentiation.threshold 1000000000

private theorem log_seven_lt : Real.log 7 < 3 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 7)
    (by norm_num : (7:ℝ) ≤ 2^3)
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h,Real.log_two_lt_d9]

private theorem uniform (global : Global Shape.Local)
    {z : ℤ} (hz : 1 < z.natAbs)
    (h2 : z.natAbs.factorization 2 = 0) (h7 : z.natAbs.factorization 7 = 0)
    (h3 : 3 ≤ z.natAbs.factorization 3) (h5 : 3 ≤ z.natAbs.factorization 5)
    {A T U : ℝ} (hA : 9 ≤ A) (harch : log ((z.natAbs : ℝ) ^ ((2:ℝ)/3) + 1) ≤ A)
    (ht : ∀ p : Nat.Primes, p.val = 2 → Shape.Local .hex p 3 (z : PadicAlgCl p.val) T)
    (hu : ∀ p : Nat.Primes, p.val = 7 → Shape.Local .hex p 3 (z : PadicAlgCl p.val) U) :
    T * log 2 + U * log 7 + (2/3:ℝ) *
      (z.natAbs.factorization 3 * log 3 + z.natAbs.factorization 5 * log 5 -
        log z.natAbs) - (1/2:ℝ) * log 3 ≤ A + 2 := by
  have hs := (((HasPrimeSum.single Nat.prime_two T).add
    (HasPrimeSum.single (by decide : Nat.Prime 7) U)).add
    ((((HasPrimeSum.single Nat.prime_three (z.natAbs.factorization 3)).add
      (HasPrimeSum.single (by decide : Nat.Prime 5) (z.natAbs.factorization 5))).sub
        (HasPrimeSum.factorization z.natAbs)).const_mul (2/3))).sub
    (HasPrimeSum.single Nat.prime_three (1/2))
  norm_num only [Nat.cast_ofNat] at hs
  refine frame global hz hs hA harch ?_
  intro p
  by_cases hp2 : p.val = 2
  · simpa [hp2,h2] using ht p hp2
  by_cases hp7 : p.val = 7
  · simpa [hp7,h7] using hu p hp7
  have h := inactive_gain p (z:=z) (by omega) h3 h5
  by_cases hp3 : p.val = 3
  · simpa [hp3] using h
  by_cases hp5 : p.val = 5
  · simpa [hp5] using h
  simpa [hp2,hp3,hp5,hp7] using h

theorem weighted_height (global : Global Shape.Local) {n : ℕ} (hn : 2^100000000 ≤ n)
    (hn' : 10 < n) {z : ℤ} (hz : z.natAbs = n-1)
    (h2 : (n-1).factorization 2 = 0) (h7 : (n-1).factorization 7 = 0)
    (h3 : 3 ≤ (n-1).factorization 3) (h5 : 3 ≤ (n-1).factorization 5)
    (short : Bool) {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (ha' : 2^a ∣ (z - Shape.ε short).natAbs)
    (hd' : 7^d ∣ (z - Shape.ε (!short)).natAbs) :
    (if short then (100:ℝ) else 40)*a*log 2 +
      100*((n-1).factorization 3)*log 3 + 100*((n-1).factorization 5)*log 5 +
      (if short then (40:ℝ) else 100)*d*log 7 ≤ 200*log n + 1200 := by
  have logn := arch_height hn
  clear hn
  have hz' : 1 < z.natAbs := by omega
  have ne (f : Bool) : z - Shape.ε f ≠ 0 := by
    unfold Shape.ε
    split <;> omega
  have ht (p : Nat.Primes) (hp : p.val = 2) :=
    active_gain p (by omega) short (ne short) ha (by rwa [hp])
  have hu (p : Nat.Primes) (hp : p.val = 7) :=
    active_gain p (by omega) (!short) (ne (!short)) hd (by rwa [hp])
  have hv := uniform global hz' (hz ▸ h2) (hz ▸ h7) (hz ▸ h3) (hz ▸ h5)
    (A := (2/3:ℝ)*log n + 1) (by linarith only [logn.1]) (by rw [hz]; exact logn.2) ht hu
  rw [hz] at hv
  have hlog : log ((n-1 : ℕ):ℝ) ≤ log n :=
    log_le_log (by exact_mod_cast show 0 < n-1 by omega) (by exact_mod_cast Nat.sub_le n 1)
  cases short <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false,
    ite_true] at hv ⊢ <;>
    linarith only [hv,hlog,log_seven_lt,Real.log_two_lt_d9,Real.log_three_lt_d9]

end Erdos699.CyclicEight
