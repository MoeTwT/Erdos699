module

public import Erdos699.EightGeoGenus
public import Erdos699.EightHighSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total multiplicity on at most twenty-five marks

For every nonnegative integer m, the graph of m(m-1) lies above
the chord through the consecutive integers k and k+1. The best k
depends on the degree. The resulting bound has no upper degree cutoff.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset ShortSpan
set_option Elab.async false
set_option maxHeartbeats 1600000

theorem integer_chord (m k : ℕ) :
    2*k*m ≤ 2*(m*(m-1)/2)+k*(k+1) := by
  have hprod : m*(m-1)+m = m*m := by
    cases m with
    | zero => rfl
    | succ m => simp only [Nat.succ_sub_one]; ring
  have h : 2 ∣ m*(m-1) := by
    rcases Nat.even_or_odd m with hm|hm
    · exact dvd_mul_of_dvd_left hm.two_dvd _
    · exact dvd_mul_of_dvd_right (show 2 ∣ m-1 by obtain ⟨r,hr⟩ := hm; omega) _
  rw [Nat.mul_div_cancel' h]
  by_cases hmk : m ≤ k
  · nlinarith [Nat.mul_le_mul hmk hmk]
  · have hk : k+1 ≤ m := by omega
    nlinarith [Nat.mul_le_mul hk hk]

theorem genus_linear {P : Finset GridPt} {μ : GridPt → ℕ} {d : ℕ}
    (h : (∑ p ∈ P, μ p * (μ p-1) / 2) ≤ (d-1)*(d-2)/2) (k : ℕ) :
    2*k*(∑ p ∈ P, μ p) ≤ (d-1)*(d-2) + P.card*(k*(k+1)) := by
  rw [mul_sum]
  refine (sum_le_sum fun p _ => integer_chord (μ p) k).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul]
  omega

private theorem rounded_budget {d : ℕ} (hd : 15 ≤ d) :
    ∃ k : ℕ, (d-1)*(d-2)+25*(k*(k+1)) < 2*k*(5*d+6) := by
  let k := (d+1)/5
  refine ⟨k,?_⟩
  have e : (d-1)*(d-2)+3*d = d*d+2 := by
    have he : d-1+1=d := by omega
    have hf : d-2+2=d := by omega
    nlinarith [congrArg (fun z => z * (d-2)) he,congrArg (fun z => z*d) hf]
  have h : d+1 = 5*k ∨ d = 5*k ∨ d = 5*k+1 ∨ d = 5*k+2 ∨ d = 5*k+3 := by
    unfold k; omega
  rcases h with h|h|h|h|h
  · have hk : 4 ≤ k := by omega
    nlinarith [congrArg (fun x => x*x) h]
  all_goals rw [h] at e hd ⊢; nlinarith

theorem total_order_25 {F : Biv} {P : Finset GridPt} {μ : GridPt → ℕ} {Q : GridPt}
    (hf : Prime F) (hd : 15 ≤ F.totalDegree) (hp : P.card ≤ 25)
    (hq : Q ∉ P) (hz : eval (center Q) F = 0)
    (hm : ∀ p ∈ P, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0) :
    (∑ p ∈ P, μ p) ≤ 5*F.totalDegree+5 := by
  obtain ⟨k,hk⟩ := rounded_budget hd
  have h := genus_linear (genus_bound hf (by omega) hq hz hm) k
  by_contra! hu
  exact hk.not_ge ((Nat.mul_le_mul_left (2*k) (show 5*F.totalDegree+6 ≤ ∑ p ∈ P, μ p
    from hu)).trans (h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _)))

end Erdos699.Peaks.Eight.Quint.Geo
