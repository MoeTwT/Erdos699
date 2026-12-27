module

public import Erdos699.EightFourRealCayley
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact normalization of the Cayley-transformed kernel

The exponent of each factor 1 + z is L − l + 1 in the unweighted
identity and L − l after adding the Jacobian dy/dθ. Both statements
include the empty group of variables.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Finset Matrix
variable {l : ℕ}

set_option maxHeartbeats 450000

private theorem chord_weights (w : Fin l → ℝ) :
    (∏ i, ∏ j ∈ Ioi i, w i * w j) = (∏ i, w i) ^ (l-1) := by
  have hswap : (∏ i : Fin l, ∏ j ∈ Ioi i, w j) =
      ∏ j : Fin l, ∏ _i ∈ Iio j, w j := prod_comm' (fun _ _ => by simp)
  simp only [prod_mul_distrib]
  rw [hswap, ← prod_mul_distrib, ← prod_pow]
  refine prod_congr rfl (fun i _ => ?_)
  rw [prod_const, prod_const, Fin.card_Ioi, Fin.card_Iio, ← pow_add]
  congr 1
  omega

theorem cayley_vandermonde {R : ℝ} (hR : R ≠ 0) (y : Fin l → ℝ) :
    (vandermonde y).det ^ 2 =
      ‖(vandermonde (fun i => cayley R (y i))).det‖ ^ 2 *
        ((R/2)^l * (∏ i, lineWeight R (y i))) ^ (l-1) := by
  let w := fun i => R / 2 * lineWeight R (y i)
  have he : (R/2)^l * (∏ i, lineWeight R (y i)) = ∏ i, w i := by
    simp only [w, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [he, ← chord_weights w, det_vandermonde, det_vandermonde]
  simp only [norm_prod, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl (fun i _ => prod_congr rfl (fun j _ => ?_))
  rw [cayley_chord hR (y j) (y i), sq (R/2)]
  unfold w
  ac_rfl

/-- The polynomial alternant whose norm square is integrated against
normalized Haar measure on the product of circles. -/
def circleAlternant (z : Fin l → ℂ) (d : ℕ) : ℂ :=
  (vandermonde z).det * ∏ i, (1 + z i)^d

theorem cayley_circle_norm {R : ℝ} (hR : R ≠ 0) (y : Fin l → ℝ) (d : ℕ) :
    ‖circleAlternant (fun i => cayley R (y i)) d‖ ^ 2 =
      ‖(vandermonde (fun i => cayley R (y i))).det‖ ^ 2 *
        (4^l / (∏ i, lineWeight R (y i))) ^ d := by
  rw [circleAlternant, norm_mul, mul_pow, norm_prod]
  simp only [norm_pow, prod_pow]
  rw [pow_right_comm _ d 2, ← prod_pow]
  simp only [cayley_one_sq hR, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]

private theorem scaled_powers (a d : ℕ) (V r W : ℝ) (h : 0 < W) :
    (V * (r ^ l * W)^a) / W^(a+d) =
      r ^ (l*a) / 4 ^ (l*d) * (V * (4^l / W)^d) := by
  rw [pow_mul, pow_mul, mul_pow, pow_add, div_pow]
  field_simp

/-- Identity before applying dy/dθ. Here the weight exponent is (l−1)+d. -/
theorem cayley_without_jacobian {R : ℝ} (hR : R ≠ 0) (y : Fin l → ℝ) (d : ℕ) :
    (vandermonde y).det ^ 2 / (∏ i, lineWeight R (y i) ^ (l-1+d)) =
      (R/2) ^ (l*(l-1)) / 4 ^ (l*d) *
      ‖circleAlternant (fun i => cayley R (y i)) d‖ ^ 2 := by
  rw [cayley_vandermonde hR, cayley_circle_norm hR, prod_pow]
  exact scaled_powers _ _ _ _ _ (prod_pos (fun _ _ => lineWeight_pos _ _))

/-- Identity with the Cayley Jacobian. Here the weight exponent is l+d,
and the scale equals R^(l²) times 2^(l²−2l(l+d)). -/
theorem cayley_with_jacobian {R : ℝ} (hR : R ≠ 0) (y : Fin l → ℝ) (d : ℕ) :
    ((vandermonde y).det ^ 2 * (∏ i, (R/2) * lineWeight R (y i))) /
        (∏ i, lineWeight R (y i) ^ (l+d)) =
      (R/2) ^ (l*l) / 4 ^ (l*d) *
      ‖circleAlternant (fun i => cayley R (y i)) d‖ ^ 2 := by
  rw [cayley_vandermonde hR, cayley_circle_norm hR, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, prod_pow]
  have he : ((R/2)^l * (∏ i, lineWeight R (y i))) ^ (l-1) *
      ((R/2)^l * (∏ i, lineWeight R (y i))) =
      ((R/2)^l * (∏ i, lineWeight R (y i))) ^ l := by
    cases l with
    | zero => simp
    | succ l => exact (pow_succ _ _).symm
  rw [mul_assoc, he]
  exact scaled_powers _ _ _ _ _ (prod_pos (fun _ _ => lineWeight_pos _ _))

end Erdos699.Peaks.Eight.FourPoint
