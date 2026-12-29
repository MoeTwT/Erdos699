module

public import Erdos699.EightExtendedSection
public import Erdos699.EightHeightLarge
import all Erdos699.EightFiveSection

/-! # Full sections up to degree twenty-seven by order 900 contact -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Finset MvPolynomial ShortSpan

set_option Elab.async false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2000000000

private theorem extended_gap {d r : ℕ} (lo : 9 ≤ d) (hi : d ≤ 27) (hr : r ≤ 8) :
    4125*(r*(900*901/2)) + 40000000*(900*(d-1)) <
      40000000*((879+2*r+1)*(879+2*r+2)/2 - (879+2*r-d+1)*(879+2*r-d+2)/2) := by
  exact (by decide +kernel : ∀ a ∈ range 28, 9 ≤ a → ∀ z ∈ range 9,
    4125*(z*(900*901/2)) + 40000000*(900*(a-1)) <
      40000000*((879+2*z+1)*(879+2*z+2)/2 - (879+2*z-a+1)*(879+2*z-a+2)/2))
    d (mem_range.mpr (by omega)) lo r (mem_range.mpr (by omega))

variable {n j : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem free_twentyseven {F : Biv} (hf : Prime F) (lo : 10 ≤ F.totalDegree)
    (hi : F.totalDegree ≤ 27) (hb : ∀ e, (F.coeff e).natAbs ≤ 2^4000)
    (hz : eval ![(n:ℤ),(j:ℤ)] F = 0) :
    ∃ μ : GridPt → ℕ,
      (∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0) ∧
      FullRows (sectionOrder μ) F.totalDegree ∧
      (∀ t < 8, ∀ s ∈ range (t+1), s ∉ Solo.strongMarks n j t → μ (t,s) = 0) := by
  obtain ⟨μ,c⟩ := Extended.equation_of_prime hf ((by decide : 9 ≤ 10).trans lo) hi
    (by decide : 3000 ≤ 4100) le_rfl hb hz
  refine ⟨restrictOrder n j μ,Extended.restricted c,?_,?_⟩
  · intro t ht
    have ht' : t < 8 := by simp at ht; omega
    refine (Extended.section_le c t).eq_of_not_lt ?_
    intro h
    have hc := (rowPoints_le hij hj hbad ht').trans ht'
    have he := Extended.section_product c hij hj hbad
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr)))
      (K:=900) (b:=879+2*(rowPoints n j t).card) (e:=984023+1997*(rowPoints n j t).card) ht'
      (by decide) (by decide) (by omega) (by omega) (by omega)
      (by
        apply lt_of_le_of_lt _ (extended_gap c.lo c.hi hc)
        exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))))
      (by omega)
    exact he.not_ge (rowPoints_weight hij hj hbad (Or.inr (Or.inl hr)) ht).le
  · intro t ht s _ hs
    simp [restrictOrder,mem_points,hs]

end Erdos699.Peaks.Eight.Quint.Geo.High
