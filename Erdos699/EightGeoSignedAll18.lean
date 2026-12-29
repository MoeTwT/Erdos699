module

public import Erdos699.EightGeoSignedFirst18
public import Erdos699.EightGeoSignedCover18R5555
public import Erdos699.EightGeoSignedCover18R6555
public import Erdos699.EightGeoSignedCover18R7555
import Mathlib.Tactic.ClearExcept

/-! # Exclusion when all four occupied row orders are at least five -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset Priced.Eighteen SignedMoment
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000

variable {n j : ℕ} {μ : GridPt → ℕ} {F : Biv}
    (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = 18) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ q : GridPt, ∀ e : Exp2, e 0 + e 1 < μ q → (shiftAt (center q) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 18)
    (hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 25)
include hij hj hn hf hd hz hm hs hN


theorem no_eighteen_5555
    (h0 : 5 ≤ sectionOrder μ 0) (h1 : 5 ≤ sectionOrder μ 1)
    (h2 : 5 ≤ sectionOrder μ 2) (h5 : 5 ≤ sectionOrder μ 5) : False := by
  have hb := Priced.budget hij hj hn hf hd (by decide) hz hm hs
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN (by omega)
  by_cases ht : 6 ≤ sectionOrder μ 2
  · exact no_eighteen_4556 hij hj hn hf hd hz hm hs hN h0 h1 ht (by omega)
  have he : Priced.profile 18 μ = ⟨18,5,5,5,5⟩ ∨
      Priced.profile 18 μ = ⟨18,6,5,5,5⟩ ∨ Priced.profile 18 μ = ⟨18,7,5,5,5⟩ := by
    clear * - h0 h1 h2 h5 ht hb
    unfold occupiedCost at hb
    simp [Priced.profile]
    by_cases ha : sectionOrder μ 5 = 5
    · exact Or.inl (by omega)
    by_cases h' : sectionOrder μ 5 = 6
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  rcases he with he|he|he <;> rw [he] at h
  · exact complete5555 hu h
  · exact complete6555 hu h
  · exact complete7555 hu h

end Erdos699.Peaks.Eight.Quint.Geo
