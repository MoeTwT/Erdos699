module

public import Erdos699.EightFourLocalInput
public import Erdos699.EightFourLocalScale
public import Erdos699.EightSix2061Alternative
import Mathlib.Tactic.Linarith

/-!
# The four-pole gap incompatible with the two polynomial lower bounds

All statements here refer to the same nonzero minor. The gap hypothesis
can be discharged by a numerator lower bound and a real upper bound.
The list of ordinary row inequalities appears explicitly as a hypothesis.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Local
open Polynomial Real Six2061 Nine
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1000000000

variable {R n t j : ℕ} {m : Fin 4 → ℕ} {P : ℚ[X]}
    {col : Fin (432*R) ↪ Fin (432*R+2)}

theorem price_of_minor
    (hin : JointSlots.Input n ⟨2,0,t,1⟩) (hlog : 12185*(R:ℝ) ≤ log n)
    (hR : 0 < R) (h₀ : m 0 = 2516*R) (h₁ : m 1 = 2392*R)
    (h₂ : m 2 = 2639*R) (h₃ : m 3 = 2453*R)
    (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (values n i))
    (hn : ((hankel (denominator poles m) P (432*R)).submatrix id col).det ≠ 0)
    (hgap : let q := ((hankel (denominator poles m) P (432*R)).submatrix id col).det
            volume R * (337574/1000000) ≤ log (q.num.natAbs:ℝ) - log |(q:ℝ)|) :
    3375740000000 ≤ price (levels n).a (levels n).b (levels n).d := by
  obtain ⟨x,hx,y,hy,z,hz,hu⟩ := denominator_input hin hlog hR h₀ h₁ h₂ h₃ hp hn
  dsimp only at hgap
  rw [log_gap hn] at hgap
  exact price_of_real_loss hx hy hz ((mul_le_mul_iff_right₀ (volume_pos hR)).mp (hgap.trans hu))

theorem minor_gap_lt
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩) (ho : ProductTree.Valid ordinary (levels n))
    (hlog : 12185*(R:ℝ) ≤ log n) (hR : 0 < R)
    (h₀ : m 0 = 2516*R) (h₁ : m 1 = 2392*R) (h₂ : m 2 = 2639*R) (h₃ : m 3 = 2453*R)
    (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (values n i))
    (hn : ((hankel (denominator poles m) P (432*R)).submatrix id col).det ≠ 0) :
    let q := ((hankel (denominator poles m) P (432*R)).submatrix id col).det
    log (q.num.natAbs:ℝ) - log |(q:ℝ)| < volume R * (337574/1000000) := by
  have hin := ((CommonPeaks.lower_cases hij hj hbad).1 hr).1
  obtain ⟨x,hx,y,hy,z,hz,hu⟩ := denominator_input hin hlog hR h₀ h₁ h₂ h₃ hp hn
  dsimp only
  rw [log_gap hn]
  exact lt_of_le_of_lt hu (mul_lt_mul_of_pos_left
    (loss_lt_of_ordinary hij hj hbad hr ho hx hy hz) (volume_pos hR))

theorem incompatible {q : ℚ} {R : ℕ}
    (hgap : log (q.num.natAbs:ℝ) - log |(q:ℝ)| < volume R * (337574/1000000))
    (hnum : 61580/1000000 * ((432*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) ≤ log (q.num.natAbs:ℝ))
    (hreal : log |(q:ℝ)| ≤ -(275994/1000000) * ((432*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ)) :
    False := by
  unfold volume at hgap
  push_cast at hnum hreal
  linarith only [hnum,hreal,hgap]

end Erdos699.Peaks.Eight.FourPoint.Local
