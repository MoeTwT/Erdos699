module

public import Erdos699.EightFourLocalWitness
public import Erdos699.EightFourFloorRank

/-!
# Reduction to the real estimate on a nonzero minor

The lower bound for the numerator and the local upper bound for the
denominator are unconditional on a putative exceptional row once the
ordinary estimates are given. The remaining strict inequality is
incompatible with a real upper estimate at the displayed constant.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Local
open Polynomial Real Six2061 Nine
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

theorem real_obstruction {n j : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩) (ho : ProductTree.Valid ordinary (levels n)) :
    ∃ R : ℕ, 5000 ≤ R ∧ 12185*(R:ℝ) ≤ log n ∧ log n < 12185*((R:ℝ)+1) ∧
    ∃ m : Fin 4 → ℕ, m 0 = 2516*R ∧ m 1 = 2392*R ∧ m 2 = 2639*R ∧ m 3 = 2453*R ∧
    ∃ P : ℚ[X], P.natDegree < ∑ i, m i ∧
      (∀ i, (X-C (poles i))^(m i) ∣ P-C (values n i)) ∧
    ∃ col : Fin (432*R) ↪ Fin (432*R+2),
      let q := ((hankel (denominator poles m) P (432*R)).submatrix id col).det
      q ≠ 0 ∧ -(275994/1000000) * ((432*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) < log |(q:ℝ)| := by
  obtain ⟨R,hR,hl,hu,m,h₀,h₁,h₂,h₃,P,hdeg,hP,col,hn,hprod,hgap⟩ :=
    joint_witness hij hj hbad hr ho
  refine ⟨R,hR,hl,hu,m,h₀,h₁,h₂,h₃,P,hdeg,hP,col,hn,?_⟩
  have hnum := Floor.rank_of_counts hR h₀ h₁ h₂ h₃
    (Int.natAbs_pos.mpr (fun h => hn (Rat.num_eq_zero.mp h))) hprod
  exact lt_of_not_ge (incompatible hgap hnum)

end Erdos699.Peaks.Eight.FourPoint.Local
