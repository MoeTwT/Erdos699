module

public import Erdos699.EightHighConclusion
import all Erdos699.EightFiveSection

/-!
# Exact support of the restricted order function

The logarithmic threshold defining a strong mark exceeds the height
of each grid evaluation. The vanishing prime factor must therefore
pass through every strong mark, including those on occupied rows.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open MvPolynomial Finset ShortSpan
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1000000000

variable {n j H : ℕ} {F : Biv} {μ : GridPt → ℕ} (c : Equation n j H F μ)
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include c hij hj hbad

theorem mark_order {p : GridPt} (hp : p ∈ points n j) : 0 < μ p := by
  have hcov : covers n j F := by
    apply covers_of_root hij hj hbad c.root
    intro t ht s hs
    have h₁ (i : Fin 2) : (![(t:ℤ),(s:ℤ)] i).natAbs ≤ 10 := by
      rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl|rfl <;> simp <;> omega
    have hb := HighContact.shift_bound ((by decide : 100 ≤ 3000).trans c.hlo)
      c.hi c.height ![(t:ℤ),(s:ℤ)] h₁ 0
    rw [shiftAt_constant] at hb
    exact hb.trans (Nat.pow_le_pow_right (by decide) (c.hhi.trans (by decide)))
  exact positive_order (hcov p.1 (mem_points.mp hp).1 p.2 (mem_points.mp hp).2) (c.upper p)

theorem support_exact (p : GridPt) : 0 < restrictOrder n j μ p ↔ p ∈ points n j := by
  by_cases hp : p ∈ points n j
  · simp only [restrictOrder, hp, iff_true]
    exact mark_order c hij hj hbad hp
  · simp [restrictOrder,hp]

theorem row_card_bound {t : ℕ} (ht : t < 8) :
    (rowPoints n j t).card ≤ sectionOrder (restrictOrder n j μ) t := by
  rw [masked (μ:=μ) ht hij hj hbad]
  calc
    _ = ∑ _p ∈ rowPoints n j t, 1 := by simp
    _ ≤ _ := sum_le_sum fun p hp => by
      obtain ⟨ht',hs⟩ := mem_rowPoints.mp hp
      subst t
      exact mark_order c hij hj hbad (mem_points.mpr ⟨ht,hs⟩)

end Erdos699.Peaks.Eight.Quint.Geo.High
