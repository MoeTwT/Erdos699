module

public import Erdos699.EightFourRealSelect
public import Erdos699.EightFreshRealParams

/-!
# The selected rational parameters in the archimedean minor bound
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.FreshArch
open Matrix Polynomial Finset

set_option maxHeartbeats 600000

/-- For four equal multiplicities, the one-variable point evaluation
estimate suffices for every selected minor and every scale. -/
theorem minor_bound {R : ℕ} {m : Fin 4 → ℕ} (D P : ℂ[X])
    (e : Fin (250*R) ↪ Fin (250*R+2)) (c : Fin 3 → ℝ)
    (h0 : m 0 = 2500*R) (h1 : m 1 = 2500*R) (h2 : m 2 = 2500*R) (h3 : m 3 = 2500*R)
    (hc : ∀ i, 0 ≤ c i)
    (ht : ∀ Q : ℂ[X], Q.natDegree ≤ 2*(250*R) → ∃ i : Fin 3, ∃ y : ℝ,
      ‖((Q*P) %ₘ D).coeff (D.natDegree-1)‖ ≤
        ‖lineSample (q i) (r i) (c i) pole m y * Q.eval (linePoint (q i) y)‖) :
    ∃ l : Fin 3 → ℕ, (∑ i, l i) = 250*R ∧
      ((250*R).factorial : ℝ) * ‖((hankel D P (250*R)).submatrix id e).det‖ ≤
        2 * 121 ^ (250*R) * ∏ i, (6 * c i) ^ l i *
          groupCost (q i) (r i) (ρ i) pole m (250*R) (l i) (L R i) :=
  three_line_minor D P e q r ρ c pole m (L R) q_injective rho_product
    (fun i => (rho_pos i).le) (fun i => (line_q_pos i).le) line_r_pos line_qr_bound
    line_gap line_pole_gap (line_decay h0 h1 h2 h3) (line_order R) hc ht

end Erdos699.Peaks.Eight.FourPoint.FreshArch
