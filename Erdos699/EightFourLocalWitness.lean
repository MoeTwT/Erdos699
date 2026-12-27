module

public import Erdos699.EightFourLocalFinish
public import Erdos699.EightFourMass
import Mathlib.Tactic.FinCases

/-!
# Joint witness for both remaining estimates

A putative exceptional row satisfying the ordinary estimates gives one
nonzero rational minor. It satisfies every good-prime lower bound and a
strict upper bound on the difference of its two real logarithms.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Local
open Polynomial Real Six2061 Nine
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

theorem joint_witness {n j : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩) (ho : ProductTree.Valid ordinary (levels n)) :
    ∃ R : ℕ, 5000 ≤ R ∧ 12185*(R:ℝ) ≤ log n ∧ log n < 12185*((R:ℝ)+1) ∧
    ∃ m : Fin 4 → ℕ, m 0 = 2516*R ∧ m 1 = 2392*R ∧ m 2 = 2639*R ∧ m 3 = 2453*R ∧
    ∃ P : ℚ[X], P.natDegree < ∑ i, m i ∧
      (∀ i, (X-C (poles i))^(m i) ∣ P-C (values n i)) ∧
    ∃ col : Fin (432*R) ↪ Fin (432*R+2),
      let q := ((hankel (denominator poles m) P (432*R)).submatrix id col).det
      q ≠ 0 ∧
      (∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
        (∏ p ∈ s, p^(best m p (432*R))) ≤ q.num.natAbs * (∏ p ∈ s, p)^2) ∧
      log (q.num.natAbs:ℝ) - log |(q:ℝ)| < volume R * (337574/1000000) := by
  have hin := ((CommonPeaks.lower_cases hij hj hbad).1 hr).1
  obtain ⟨R,hR,hl,hu⟩ := choose_scale hin.large
  let m : Fin 4 → ℕ := ![2516*R,2392*R,2639*R,2453*R]
  have hm : ∀ i : Fin 4, 432*R < m i := by
    intro i
    fin_cases i
    · change 432*R < 2516*R
      omega
    · change 432*R < 2392*R
      omega
    · change 432*R < 2639*R
      omega
    · change 432*R < 2453*R
      omega
  obtain ⟨P,hdeg,hP⟩ := interpolant poles_injective (values n) m (fun i => Nat.zero_lt_of_lt (hm i))
  obtain ⟨col,hn,hprod⟩ := prime_product (by omega : 2 ≤ n) hm hP
  refine ⟨R,hR,hl,hu,m,rfl,rfl,rfl,rfl,P,hdeg,hP,col,hn,hprod,?_⟩
  exact minor_gap_lt (m:=m) hij hj hbad hr ho hl (by omega) rfl rfl rfl rfl hP hn

end Erdos699.Peaks.Eight.FourPoint.Local
