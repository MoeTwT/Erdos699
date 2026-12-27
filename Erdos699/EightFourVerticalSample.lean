module

public import Erdos699.EightFourVerticalParts
public import Erdos699.EightFourVerticalSum
import Mathlib.Tactic.FinCases

/-!
# A sample dominating every one-variable test polynomial

The total simple residue is zero because the degree gap is at least
two. The jumps in the interpolation values are n−1, −1 and 2.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Vertical
open Polynomial Finset
set_option maxHeartbeats 2000000

theorem sample {n k : ℕ} (hn : 2 ≤ n) {m : Fin 4 → ℕ} (hm : ∀ i, 0 < m i)
    (hdeg : 2*k+1 < ∑ i, m i) {P : ℂ[X]}
    (hp : ∀ i, (X-C (Arch.pole i:ℂ))^(m i) ∣ P-C (values n i:ℂ))
    (Q : ℂ[X]) (hd : Q.natDegree ≤ 2*k) :
    let D := denominator (fun i => (Arch.pole i:ℂ)) m
    ∃ i : Fin 3, ∃ y : ℝ, ‖((Q*P) %ₘ D).coeff (D.natDegree-1)‖ ≤
      ‖lineSample (Arch.q i) (Arch.r i) (jumps n i) Arch.pole m y *
        Q.eval (linePoint (Arch.q i) y)‖ := by
  have ht : Function.Injective (fun i => (Arch.pole i:ℂ)) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [Arch.pole] at h
  obtain ⟨R,hr,hs,hw,he⟩ := parts (Q:=Q) ht hm hp (by omega)
  obtain ⟨i,hi⟩ := some_line hn (fun j => (R j).coeff (m j-1)) hs
  obtain ⟨y,hy⟩ := sample_of_mass (line_sum i hr) (Arch.line_r_pos i)
  let z := linePoint (Arch.q i) y
  have hz (j : Fin 4) : z ≠ (Arch.pole j:ℂ) := by
    apply sub_ne_zero.mp
    unfold z; rw [line_sub]
    exact ray_ne (sub_ne_zero.mpr (line_ne i j)) _
  have hc : 0 ≤ jumps n i := by
    fin_cases i <;> norm_num [jumps]
    exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨i,y,?_⟩
  rw [hw, weight_eq _ _ _ _ (Arch.line_r_pos i) hc,he z hz]
  have hu := mul_le_mul_of_nonneg_left hy hc
  dsimp only [z] at *
  linarith only [hi,hu]

end Erdos699.Peaks.Eight.FourPoint.Vertical
