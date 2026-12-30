module

public import Erdos699.EightLiftLineBound
public import Erdos699.EightLiftBundle

/-! # A single estimate for any number of selected lines -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.LiftDigit
open PascalBlock Finset Residual
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    {L S : Finset ℕ} {t e r : ℕ → ℕ} (hl : ∀ l ∈ L, l ≤ 14)
    (h : ∀ p ∈ S, allowed n j L p (t p) (e p) (r p))

include hij hj hr hl h

theorem joint_lines (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    (bundle j L S t e r * (360 * sharedMass n j))^9000000 *
       (2^874 * sparePeaks n j)^1000000 < n^(9000000 * L.card + 2750265) := by
  apply parallel_bound hij hj hbad hr hl _ (bundle_dvd hij hj hbad h)
  exact product_coprime (S:=S) (fun p hp => ⟨(h p hp).1, (h p hp).2.1⟩)
    (fun p => charge L j p (t p) (e p) (r p))

theorem lines_exclusion
    (hc : n^(9000000 * L.card + 2750265) ≤
      (bundle j L S t e r * (360 * sharedMass n j))^9000000 *
        (2^874 * sparePeaks n j)^1000000) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) :=
  Classical.byContradiction fun hf => (joint_lines hij hj hr hl h hf).not_ge hc

end Erdos699.Peaks.Eight.LiftDigit
