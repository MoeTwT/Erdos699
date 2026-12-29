module

public import Erdos699.EightExtendedPair
public import Erdos699.EightUniformTwenty

/-! # The same local orders witness full sections and both interpolation bounds -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Extended
open Finset MvPolynomial ShortSpan Nine
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000000000

variable {n j : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem sections {F : Biv} (hf : Prime F) (lo : 10 ≤ F.totalDegree)
    (hi : F.totalDegree ≤ 27) (hb : ∀ e, (F.coeff e).natAbs ≤ 2^4000)
    (hz : eval ![(n:ℤ),(j:ℤ)] F = 0) :
    21 ≤ F.totalDegree ∧ ∃ μ : GridPt → ℕ,
      (∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0) ∧
      FullRows (sectionOrder μ) F.totalDegree ∧
      (∀ t < 8, ∀ s ∈ range (t+1), s ∉ Solo.strongMarks n j t → μ (t,s) = 0) ∧
      Data F.totalDegree (levels n) (occupiedOrders μ) ∧
      33*sectionOrder μ 5 + 77*sectionOrder μ 1 + 91*sectionOrder μ 0 +
        58*sectionOrder μ 2 ≤ 76*F.totalDegree ∧
      55*sectionOrder μ 5 + 116*sectionOrder μ 1 + 110*sectionOrder μ 0 +
        101*sectionOrder μ 2 ≤ 116*F.totalDegree := by
  have hd : 21 ≤ F.totalDegree := by
    by_contra! hu
    obtain ⟨ν,hν⟩ := High.equation_of_prime hf (by omega) (by omega)
      (by decide : 3000 ≤ 4100) le_rfl hb hz
    exact reject_twenty hij hj hbad hr hν
  obtain ⟨μ,c⟩ := equation_of_prime hf (by omega) hi (by decide : 3000 ≤ 4100) le_rfl hb hz
  obtain ⟨ν,hν,hs,hv⟩ := free_twentyseven hij hj hbad hr hf lo hi hb hz
  have he : FullRows (sectionOrder (restrictOrder n j μ)) F.totalDegree := by
    intro t ht
    have ht' : t < 8 := by simp at ht; omega
    refine (section_le c t).antisymm ((hs t ht).ge.trans ?_)
    refine sum_le_sum fun s hs' => ?_
    by_cases hh : s ∈ Solo.strongMarks n j t
    · simp only [restrictOrder,mem_points,ht',hh,and_self,ite_true]
      obtain ⟨e,he,hle⟩ := c.upper (t,s)
      exact (le_of_not_gt fun h => (mem_support_iff.mp he) (hν (t,s) e h)).trans hle
    rw [hv t ht' s hs' hh]
    exact Nat.zero_le _
  have hp : 0 < F.totalDegree := by omega
  refine ⟨hd,restrictOrder n j μ,restricted c,he,?_,limits5102 c hij hj hbad hr,
    cut87 hf hp hz (restricted c) he (signed87_full hij hj (large hij hj hbad)),
    cut118 hf hp hz (restricted c) he (signed118_full hij hj)⟩
  intro t ht s _ hs'
  simp [restrictOrder,mem_points,hs']

end Erdos699.Peaks.Eight.Quint.Geo.High.Extended
