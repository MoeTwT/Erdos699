module

public import Erdos699.EightLiftThirdBundle
public import Erdos699.EightLiftLineBound

/-! # A single four-line estimate for all four cells at digit three

Both base powers and the higher block enter the same inequality.
The factor four in the bound on the line product costs eighteen
of the reserved powers of two.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.LiftDigit
open PascalBlock Finset Residual
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

private theorem cancel_four {A C n : ℕ}
    (h : A * (2^874 * C)^1000000 < (4*n^4)^9000000 * n^2750265) :
    A * (2^856 * C)^1000000 < n^38750265 := by
  rw [show (2:ℕ)^874 = 4^9 * 2^856 by decide +kernel, Nat.mul_assoc (4^9) (2^856),
    mul_pow (4^9), ← pow_mul 4 9, Nat.mul_left_comm A, mul_pow 4 (n^4), ← pow_mul n 4,
    Nat.mul_assoc ((4:ℕ)^9000000), ← pow_add] at h
  exact Nat.lt_of_mul_lt_mul_left h

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    {S : Finset ℕ} {t e r : ℕ → ℕ}
    (h : ∀ p ∈ S, thirdAllowed n j p (t p) (e p) (r p))

include hij hj hr h

theorem third_bound (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    (powerProduct S e ^ 2 * powerProduct S r * (360 * sharedMass n j))^9000000 *
      (2^856 * sparePeaks n j)^1000000 < n^38750265 := by
  have hc (f : ℕ → ℕ) : Nat.Coprime (powerProduct S f) (720 * sharedMass n j) :=
    product_coprime (S:=S) (fun p hp => ⟨(h p hp).1,(h p hp).2.1⟩) f
  apply cancel_four
  refine (charged_bound hij hj hbad hr (third_lines_pos hij hj hbad)
    (((hc e).pow_left 2).mul_left (hc r)) (third_bundle_dvd hij hj hbad h)
    (spare_peaks_dvd hij hj hbad hr)).trans_le ?_
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (third_lines_lt hij hj).le _)

theorem third_exclusion
    (hc : n^38750265 ≤ (powerProduct S e ^ 2 * powerProduct S r * (360 * sharedMass n j))^9000000 *
      (2^856 * sparePeaks n j)^1000000) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) :=
  Classical.byContradiction fun hf => (third_bound hij hj hr h hf).not_ge hc

end Erdos699.Peaks.Eight.LiftDigit
