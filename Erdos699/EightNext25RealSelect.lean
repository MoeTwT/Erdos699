module

public import Erdos699.EightNext25Scale
import Mathlib.Tactic.Positivity

/-!
# Selecting samples before the change of scale

The same column embedding occurs on both sides of the selection step.
The bound uses the pole distances and the separation radii in the small
coordinates, while every sample hypothesis is in the original coordinates.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25
open Matrix Finset Polynomial FourPoint

set_option maxHeartbeats 2300000
set_option Elab.async false

theorem scaled_three_line_minor {k : ℕ} (D P : ℂ[X]) (e : Fin k ↪ Fin (k+2))
    (q r s ρ c : Fin 3 → ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (L : Fin 3 → ℕ)
    (hinj : Function.Injective q) (hρ : ∀ i j, i ≠ j → (q j - q i)^2 = ρ i * ρ j)
    (hp : ∀ i, 0 ≤ ρ i) (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (hb : ∀ i, (1+q i)^2 + (s i)^2 ≤ 121)
    (hg : ∀ i j, i ≠ j → (s i)^2 + (s j)^2 ≤ (q i - q j)^2)
    (hd : ∀ i u, r i ≤ |q i - t u|)
    (hL : ∀ i, Reserve.Available (q i) (r i) (s i) t m (L i) k)
    (hl : ∀ i, k ≤ L i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ Q : ℂ[X], Q.natDegree ≤ 2*k → ∃ i : Fin 3, ∃ y : ℝ,
      ‖((Q*P) %ₘ D).coeff (D.natDegree-1)‖ ≤
        ‖lineSample (16*q i) (16*r i) (c i) (fun j => 16*t j) m y *
          Q.eval (linePoint (16*q i) y)‖) :
    ∃ l : Fin 3 → ℕ, (∑ i, l i) = k ∧
      (16:ℝ)^(k * ∑ j, m j) * ((k.factorial : ℝ) * ‖((hankel D P k).submatrix id e).det‖) ≤
        16^(k*(k+2)) * (2 * 121 ^ k * ∏ i, (6 * c i) ^ l i *
          groupCost (q i) (r i) (ρ i) t m k (l i) (L i)) := by
  let x (j : Fin 3 × ℝ) := linePoint (q j.1) j.2
  let w (j : Fin 3 × ℝ) := lineSample (q j.1) (r j.1) (c j.1) t m j.2
  let v (j : Fin 3 × ℝ) := lineSample (16*q j.1) (16*r j.1) (c j.1)
    (fun i => 16*t i) m (16*j.2)
  obtain ⟨f,hf⟩ := Select.hankel_bound D P e (fun j => 16*x j) v (fun Q hQ => by
    obtain ⟨i,y,he⟩ := h Q hQ
    refine ⟨(i,y/16),?_⟩
    dsimp only [x,v]
    rw [← point_scale,mul_div_cancel₀ _ (by norm_num : (16:ℝ) ≠ 0)]
    exact he)
  let a := fun i => (f i).1
  let y := fun i => (f i).2
  rw [norm_mul,Complex.norm_natCast] at hf
  have hscale := selected_scale e (fun i => x (f i)) (fun i => w (f i))
    (fun i => v (f i)) (∑ j, m j) (fun i => sample_scale _ _ _ _ _ _)
  have hbound := Reserve.weighted_line_majorant e a q r s ρ c y t m L hinj hρ hp hq hr hs
    hb hg hd hL hl hc
  refine ⟨fun i => (lineGroup a i).card,lineGroup_total a,?_⟩
  exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans (hscale.trans
    (mul_le_mul_of_nonneg_left hbound (by positivity)))

end Erdos699.Peaks.Eight.Hk.Next25
