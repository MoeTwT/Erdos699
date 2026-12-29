module

public import Erdos699.EightGenusExtract
public import Erdos699.EightGenusD19SmallCover
public import Erdos699.EightGenusD19MidCover
public import Erdos699.EightGenusD19LargeCover
import Mathlib.Tactic.ClearExcept

/-!
# The five remaining families in degree nineteen

Together with the four full sections, the intersection bound limits
the first family to a single potential increment on row five. For
the second family it allows two increments there or one on row two.
All other families have their row orders fixed.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset Priced.Nineteen SignedMoment
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000

variable {n j : ℕ} {μ : GridPt → ℕ} {F : Biv}
    (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = 19) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ q : GridPt, ∀ e : Exp2, e 0 + e 1 < μ q → (shiftAt (center q) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 19)
    (hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 25)
include hij hj hn hf hd hz hm hs hN

theorem no_nineteen_4656
    (h0 : 5 ≤ sectionOrder μ 0) (h1 : 6 ≤ sectionOrder μ 1)
    (h2 : 6 ≤ sectionOrder μ 2) (h5 : 4 ≤ sectionOrder μ 5) : False := by
  have hb := Priced.budget hij hj hn hf hd (by decide) hz hm hs
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN (by omega)
  have he : Priced.profile 19 μ = ⟨19,4,6,5,6⟩ ∨
      Priced.profile 19 μ = ⟨19,5,6,5,6⟩ := by
    clear * - h0 h1 h2 h5 hb
    unfold occupiedCost at hb
    simp [Priced.profile]
    by_cases ha : sectionOrder μ 5 = 4
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  rcases he with he|he <;> rw [he] at h
  · exact complete4656 hu h
  · exact complete5656 hu h

theorem no_nineteen_5655
    (h0 : 5 ≤ sectionOrder μ 0) (h1 : 6 ≤ sectionOrder μ 1)
    (h2 : 5 ≤ sectionOrder μ 2) (h5 : 5 ≤ sectionOrder μ 5) : False := by
  have hb := Priced.budget hij hj hn hf hd (by decide) hz hm hs
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN (by omega)
  have he : Priced.profile 19 μ = ⟨19,5,6,5,5⟩ ∨
      Priced.profile 19 μ = ⟨19,6,6,5,5⟩ ∨
      Priced.profile 19 μ = ⟨19,7,6,5,5⟩ ∨
      Priced.profile 19 μ = ⟨19,5,6,5,6⟩ := by
    clear * - h0 h1 h2 h5 hb
    unfold occupiedCost at hb
    simp [Priced.profile]
    by_cases ha : sectionOrder μ 2 = 5
    · by_cases hb' : sectionOrder μ 5 = 5
      · exact Or.inl (by omega)
      by_cases hc : sectionOrder μ 5 = 6
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  rcases he with he|he|he|he <;> rw [he] at h
  · exact complete5655 hu h
  · exact complete6655 hu h
  · exact complete7655 hu h
  · exact complete5656 hu h

theorem no_nineteen_5746
    (h0 : 4 ≤ sectionOrder μ 0) (h1 : 7 ≤ sectionOrder μ 1)
    (h2 : 6 ≤ sectionOrder μ 2) (h5 : 5 ≤ sectionOrder μ 5) : False := by
  have hb := Priced.budget hij hj hn hf hd (by decide) hz hm hs
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN (by omega)
  have he : Priced.profile 19 μ = ⟨19,5,7,4,6⟩ := by
    clear * - h0 h1 h2 h5 hb
    unfold occupiedCost at hb
    simp [Priced.profile]
    omega
  rw [he] at h
  exact complete5746 hu h

theorem no_nineteen_6565
    (h0 : 6 ≤ sectionOrder μ 0) (h1 : 5 ≤ sectionOrder μ 1)
    (h2 : 5 ≤ sectionOrder μ 2) (h5 : 6 ≤ sectionOrder μ 5) : False := by
  have hb := Priced.budget hij hj hn hf hd (by decide) hz hm hs
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN (by omega)
  have he : Priced.profile 19 μ = ⟨19,6,5,6,5⟩ := by
    clear * - h0 h1 h2 h5 hb
    unfold occupiedCost at hb
    simp [Priced.profile]
    omega
  rw [he] at h
  exact complete6565 hu h

theorem no_nineteen_6737
    (h0 : 3 ≤ sectionOrder μ 0) (h1 : 7 ≤ sectionOrder μ 1)
    (h2 : 7 ≤ sectionOrder μ 2) (h5 : 6 ≤ sectionOrder μ 5) : False := by
  have hb := Priced.budget hij hj hn hf hd (by decide) hz hm hs
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN (by omega)
  have he : Priced.profile 19 μ = ⟨19,6,7,3,7⟩ := by
    clear * - h0 h1 h2 h5 hb
    unfold occupiedCost at hb
    simp [Priced.profile]
    omega
  rw [he] at h
  exact complete6737 hu h

end Erdos699.Peaks.Eight.Quint.Geo
