module

public import Erdos699.EightRaisedRoot
public import Erdos699.EightHighTwentyAt25
import all Erdos699.EightFiveSection

/-! # Degree-reduced interpolation bounds at twenty-five marks -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Finset MvPolynomial ShortSpan Solo TwentyThree
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem bounded_prime {F : Biv} (hf : Prime F) (hd' : F.totalDegree ≤ 20)
    (ht : ∀ e, (F.coeff e).natAbs ≤ 2^4000) (hz' : eval ![(n:ℤ),(j:ℤ)] F = 0) :
    ∃ μ, Equation n j 4100 F μ := by
  have hr : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have lo : 9 ≤ F.totalDegree := by
    by_contra! hs
    have hx : covers n j F := by
      apply covers_of_root hij hj hbad hz'
      intro t hst s ht'
      have hp (i : Fin 2) : (![(t:ℤ),(s:ℤ)] i).natAbs ≤ 10 := by
        rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl | rfl <;> simp <;> omega
      have he := HighContact.shift_bound (F:=F) (by decide : 100 ≤ 4100) hd' ht
        ![(t:ℤ),(s:ℤ)] hp 0
      rw [shiftAt_constant] at he
      exact he.trans (Nat.pow_le_pow_right (by decide) (by decide))
    have hl : 6 ≤ F.totalDegree := by
      by_contra! h
      exact hf.ne_zero (Balance.quintic_zero hij hj hbad hr (Nat.le_of_lt_succ h) hx)
    choose μ hu hv using fun p : GridPt => local_order hf.ne_zero (center p)
    apply Balance.low_exclusion hij hj hbad hr Wide.Sweep.checked7 Wide.Sweep.checked8
      (F:=F) (μ:=μ) _ (Nat.le_of_lt_succ hs)
    refine ⟨hf,hl,by omega,ht,hz',fun p _ => hu p,fun p _ => hv p,?_⟩
    intro p hp
    exact positive_order (hx p.1 (mem_points.mp hp).1 p.2 (mem_points.mp hp).2) (hu p)
  obtain ⟨μ,c⟩ := equation_of_prime hf lo hd' (by decide : 3000 ≤ 4100) (by decide) ht hz'
  exact ⟨μ,c⟩

theorem raised_cap25 (hc : strongCount n j ≤ 25) {k : ℕ} (hk : 21 ≤ k) (hu : k ≤ 35)
    (m : GridPt → ℕ) (hw : (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ 20*k-171) :
    (∑ p ∈ points n j, m p * score n j p) ≤ 1000000*k+136 := by
  by_contra! h
  obtain ⟨F,hf,hd,ht,hz⟩ := raised_score hij hj hbad (Or.inr (Or.inl hr))
    (Or.inl rfl : 20 = 20 ∨ 20 = 21) hk hu m hw h
  obtain ⟨μ,c⟩ := bounded_prime hij hj hbad hr hf hd.le ht hz
  exact hd.not_ge (twenty_at25 hij hj hbad hr hc c)

theorem raised_equation25 (hc : strongCount n j ≤ 25) {k : ℕ} (hk : 21 ≤ k) (hu : k ≤ 35)
    (m : GridPt → ℕ) (hw : (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ raisedBudget 21 k)
    (h : 1000000*k+136 < ∑ p ∈ points n j, m p * score n j p) :
    ∃ F μ, Equation n j 4100 F μ ∧ F.totalDegree = 20 := by
  obtain ⟨F,hf,hd,ht,hz⟩ := raised_score hij hj hbad (Or.inr (Or.inl hr))
    (Or.inr rfl : 21 = 20 ∨ 21 = 21) hk hu m hw h
  obtain ⟨μ,c⟩ := bounded_prime hij hj hbad hr hf (by omega) ht hz
  exact ⟨F,μ,c,Nat.le_antisymm c.hi (twenty_at25 hij hj hbad hr hc c)⟩

end Erdos699.Peaks.Eight.Quint.Geo.High
