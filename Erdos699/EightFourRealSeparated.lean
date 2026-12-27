module

public import Erdos699.EightFourRealGroups
public import Erdos699.EightFourRealCayley

/-!
# Three separate real Vandermonde kernels for a prescribed line assignment
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Matrix Finset
variable {k : ℕ}

set_option maxHeartbeats 500000

def lineKernel {l : ℕ} (R : ℝ) (L : ℕ) (y : Fin l → ℝ) : ℝ :=
  (vandermonde y).det ^ 2 / (∏ i, lineWeight R (y i) ^ L)

def linePrice (q ρ : ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (k l : ℕ) : ℝ :=
  ρ ^ (l * (k-l)) / Real.exp (poleRate q t m) ^ l

private theorem grouped_denominator (a : Fin k → Fin 3) (q r : Fin 3 → ℝ)
    (y : Fin k → ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (L : Fin 3 → ℕ) :
    (∏ i, Real.exp (poleRate (q (a i)) t m) * (1 + (y i / r (a i))^2) ^ L (a i)) =
      ∏ c, Real.exp (poleRate (q c) t m) ^ (lineGroup a c).card *
        ∏ i, lineWeight (r c) (groupHeights a y c i) ^ L c := by
  rw [← prod_fiberwise univ a]
  apply prod_congr rfl
  intro c _
  calc
    _ = ∏ i ∈ lineGroup a c, Real.exp (poleRate (q c) t m) * lineWeight (r c) (y i) ^ L c := by
      refine prod_congr rfl (fun i hi => ?_)
      rw [(mem_filter.mp hi).2]
      rfl
    _ = _ := by
      rw [prod_mul_distrib, prod_const, group_prod]
      rfl

theorem separated_kernel {e : Fin k ↪ Fin (k+2)} (a : Fin k → Fin 3) (q r ρ : Fin 3 → ℝ)
    (y : Fin k → ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (L : Fin 3 → ℕ)
    (hinj : Function.Injective q) (hρ : ∀ c d, c ≠ d → (q d - q c)^2 = ρ c * ρ d)
    (hq : ∀ c, 0 ≤ q c) (hr : ∀ c, 0 < r c)
    (hb : ∀ c, (1+q c)^2 + (r c)^2 ≤ 121)
    (hg : ∀ c d, c ≠ d → (r c)^2 + (r d)^2 ≤ (q c - q d)^2)
    (hd : ∀ c u, r c ≤ |q c - t u|)
    (hL : ∀ c, 2 * ((L c + k : ℕ) : ℝ) ≤ ∑ u, (m u : ℝ) * (r c/(q c-t u))^2) :
    let x := fun i => linePoint (q (a i)) (y i)
    ‖(vandermonde x).det * (Matrix.of fun i j => x i ^ (e j).val).det /
        (∏ i, ∏ u, (x i - (t u : ℂ)) ^ m u)‖ ≤
      2 * 121 ^ k * ∏ c, linePrice (q c) (ρ c) t m k (lineGroup a c).card *
        lineKernel (r c) (L c) (groupHeights a y c) := by
  refine (line_kernel_bound e (fun i => q (a i)) y (fun i => r (a i)) t m (fun i => L (a i))
    (fun i => hq _) (fun i => hr _) (fun i => hb _)
    (fun i j h => hg (a i) (a j) (fun he => h (congrArg q he)))
    (fun i => hd _) (fun i => hL _)).trans_eq ?_
  rw [line_pair_grouping a q ρ y hinj hρ, grouped_denominator, mul_div_assoc, ← prod_div_distrib]
  congr 1
  refine prod_congr rfl (fun c _ => ?_)
  rw [linePrice, lineKernel, div_mul_div_comm, mul_comm ((_ : ℝ) ^ 2)]

end Erdos699.Peaks.Eight.FourPoint
