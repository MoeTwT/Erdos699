module

public import Erdos699.EightSquarePair
public import Erdos699.EightSquareWeights
public import Erdos699.EightCommonWeights
public import Erdos699.EightResidualDivisor
public import Erdos699.EightRowFactors
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.SpectralBound.Inequality

/-!
# A squarefree divisor of the product of the two lower indices

Remove the largest square and the four small primes from n(n-1).
The remaining squarefree integer divides j(n-j) and the product of
the common divisors from the first two rows of the residue triangle.
In either order 2061 or 2071 its tenth power must exceed n.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Residual
set_option maxHeartbeats 2200000

theorem pair_square_quotient {n j T R D : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩ ∨ residues n 3 = ⟨2,0,7,1⟩)
    (he : n*(n-1) = T^2 * (R*D)) (hD : D ∣ 210) : n < R^10 := by
  obtain ⟨ha,hb,hd⟩ := SquareWeights.peaks hij hj hbad hr
  exact CyclicEight.Squares.pair_bound
    (global_of_spectral @Spectral.inequality localBridge)
    (large hij hj hbad) (by omega) ha hb hd (CommonPeaks.pair_weight hij hj hbad hr) he hD

private theorem endpoint_prime {n j p : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p.Prime) (hp11 : 11 ≤ p) (hd : p ∣ n*(n-1)) :
    p ∣ Nat.gcd (j*(n-j)) (common n j 0 * common n j 1) := by
  rcases hp.dvd_mul.mp hd with h|h
  · have hpj := (row_prime_divides hij hj hbad hp (by omega) h).1
    exact Nat.dvd_gcd (dvd_mul_of_dvd_left hpj _) (dvd_mul_of_dvd_left
      ((Nat.dvd_gcd h hpj).trans (dvd_common (n:=n) (j:=j) (t:=0) (u:=0) le_rfl)) _)
  have hm : p ∣ j ∨ p ∣ n-j := by
    simpa only [pow_one] using
      (mid_power_index hij hj hbad hp hp11 (by decide : 0 < 1) (by rwa [pow_one])).imp
        And.left And.left
  refine Nat.dvd_gcd (hp.dvd_mul.mpr hm) (dvd_mul_of_dvd_right ?_ _)
  rcases hm with h₁|h₂
  · exact (Nat.dvd_gcd h h₁).trans (dvd_common (n:=n) (j:=j) (t:=1) (u:=0) (by decide))
  · have h' : p ∣ j-1 := by
      rw [show j-1 = n-1-(n-j) by omega]
      exact Nat.dvd_sub h h₂
    exact (Nat.dvd_gcd h h').trans (dvd_common (n:=n) (j:=j) (t:=1) (u:=1) le_rfl)

theorem endpoint_squarefree_dvd {n j R : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hs : Squarefree R) (hc : R.Coprime 210) (hd : R ∣ n*(n-1)) :
    R ∣ j*(n-j) ∧ R ∣ common n j 0 * common n j 1 := by
  apply Nat.dvd_gcd_iff.mp
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hpe
  have hle := ((hp.pow_dvd_iff_le_factorization hs.ne_zero).mp hpe).trans
    (hs.natFactorization_le_one p)
  rcases Nat.eq_or_lt_of_le hle with he|he
  · rw [he,pow_one] at hpe ⊢
    have hp11 : 11 ≤ p := by
      by_contra! h
      have hp210 : p ∣ 210 := by
        interval_cases p <;> first | decide | exact absurd hp (by decide)
      have hh := Nat.dvd_gcd hpe hp210
      rw [hc.gcd_eq_one] at hh
      exact hp.not_dvd_one hh
    exact endpoint_prime hij hj hbad hp hp11 (hpe.trans hd)
  · rw [show e = 0 by omega,pow_zero]
    exact one_dvd _

theorem squarefree_endpoints {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩ ∨ residues n 3 = ⟨2,0,7,1⟩) :
    ∃ T R D : ℕ, n*(n-1) = T^2 * (R*D) ∧ D ∣ 210 ∧ Squarefree (R*D) ∧
      R.Coprime 210 ∧ n < R^10 ∧ R ∣ j*(n-j) ∧ R ∣ common n j 0 * common n j 1 := by
  obtain ⟨T,Q,hQ,hs⟩ := exists_sq_mul_squarefree (n*(n-1))
  let D := Q.gcd 210
  let R := Q/D
  have hD : D ∣ 210 := Nat.gcd_dvd_right _ _
  have hRD : R*D = Q := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hr' : n*(n-1) = T^2*(R*D) := by rw [hRD,hQ]
  have hcop : R.Coprime 210 := Nat.coprime_div_gcd_of_squarefree hs
  have hDR : R ∣ Q := dvd_of_mul_right_eq _ hRD
  exact ⟨T,R,D,hr',hD,hRD.symm ▸ hs,hcop,pair_square_quotient hij hj hbad hr hr' hD,
    endpoint_squarefree_dvd hij hj hbad (hs.squarefree_of_dvd hDR) hcop
      (hDR.trans (dvd_of_mul_left_eq _ hQ))⟩

end Erdos699.Peaks.Eight
