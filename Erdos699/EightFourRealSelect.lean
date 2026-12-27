module

public import Erdos699.EightFourRealSample
public import Erdos699.EightFourSelectMoment

/-!
# Three-line estimate for a Hankel minor

Apply the one-variable criterion to choose k samples and then discard
the sample heights. Only the three group sizes remain.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Matrix Polynomial Finset

set_option maxHeartbeats 600000

theorem three_line_minor {k : ℕ} (D P : ℂ[X]) (e : Fin k ↪ Fin (k+2))
    (q r ρ c : Fin 3 → ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (L : Fin 3 → ℕ)
    (hinj : Function.Injective q) (hρ : ∀ i j, i ≠ j → (q j - q i)^2 = ρ i * ρ j)
    (hp : ∀ i, 0 ≤ ρ i) (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 < r i)
    (hb : ∀ i, (1+q i)^2 + (r i)^2 ≤ 121)
    (hg : ∀ i j, i ≠ j → (r i)^2 + (r j)^2 ≤ (q i - q j)^2)
    (hd : ∀ i u, r i ≤ |q i - t u|)
    (hL : ∀ i, 2 * ((L i + k : ℕ) : ℝ) ≤ ∑ u, (m u : ℝ) * (r i/(q i-t u))^2)
    (hl : ∀ i, k ≤ L i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ Q : ℂ[X], Q.natDegree ≤ 2*k → ∃ i : Fin 3, ∃ y : ℝ,
      ‖((Q*P) %ₘ D).coeff (D.natDegree-1)‖ ≤
        ‖lineSample (q i) (r i) (c i) t m y * Q.eval (linePoint (q i) y)‖) :
    ∃ l : Fin 3 → ℕ, (∑ i, l i) = k ∧
      (k.factorial : ℝ) * ‖((hankel D P k).submatrix id e).det‖ ≤
        2 * 121 ^ k * ∏ i, (6 * c i) ^ l i *
          groupCost (q i) (r i) (ρ i) t m k (l i) (L i) := by
  let x (j : Fin 3 × ℝ) := linePoint (q j.1) j.2
  let w (j : Fin 3 × ℝ) := lineSample (q j.1) (r j.1) (c j.1) t m j.2
  obtain ⟨f,hf⟩ := Select.hankel_bound D P e x w (fun Q hQ => by
    obtain ⟨i,y,he⟩ := h Q hQ
    exact ⟨(i,y),he⟩)
  let a := fun i => (f i).1
  let y := fun i => (f i).2
  rw [norm_mul, Complex.norm_natCast] at hf
  exact ⟨fun i => (lineGroup a i).card, lineGroup_total a,
    hf.trans (weighted_line_majorant e a q r ρ c y t m L hinj hρ hp hq hr hb hg hd hL hl hc)⟩

end Erdos699.Peaks.Eight.FourPoint
