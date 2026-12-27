module

public import Erdos699.EightFineOrdinary
public import Erdos699.EightFourLocalObstruction

/-!
# The four-pole obstruction for every exceptional row of pattern 2061

The seventy-five ordinary bounds follow from the slot input already
forced by the exceptional row.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Local
open Polynomial Real Nine

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1000000000

theorem order_witness {n j : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩) :
    ∃ R : ℕ, 5000 ≤ R ∧ 12185*(R:ℝ) ≤ log n ∧ log n < 12185*((R:ℝ)+1) ∧
    ∃ m : Fin 4 → ℕ, m 0 = 2516*R ∧ m 1 = 2392*R ∧ m 2 = 2639*R ∧ m 3 = 2453*R ∧
    ∃ P : ℚ[X], P.natDegree < ∑ i, m i ∧
      (∀ i, (X-C (poles i))^(m i) ∣ P-C (values n i)) ∧
    ∃ col : Fin (432*R) ↪ Fin (432*R+2),
      let q := ((hankel (denominator poles m) P (432*R)).submatrix id col).det
      q ≠ 0 ∧ -(275994/1000000) * ((432*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) < log |(q:ℝ)| := by
  have hinput := ((CommonPeaks.lower_cases hij hj hbad).1 hr).1
  exact real_obstruction hij hj hbad hr (FineRows.ordinary_valid hinput)

end Erdos699.Peaks.Eight.FourPoint.Local
