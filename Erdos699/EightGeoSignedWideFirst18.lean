module

public import Erdos699.EightGenusExtract
public import Erdos699.EightGeoSignedWideCover18R4556
public import Erdos699.EightGeoSignedWideCover18R5556
public import Erdos699.EightGeoSignedWideCover18R5646
import Mathlib.Tactic.ClearExcept

/-! # The degree eighteen families with order at least six on row two -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset Priced.Full18 SignedMoment
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000

variable {n j : ℕ} {μ : GridPt → ℕ} {F : Biv}
    (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = 18) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ q : GridPt, ∀ e : Exp2, e 0 + e 1 < μ q → (shiftAt (center q) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 18)
include hij hj hn hf hd hz hm hs

theorem no_eighteen_4556_all
    (h0 : 5 ≤ sectionOrder μ 0) (h1 : 5 ≤ sectionOrder μ 1)
    (h2 : 6 ≤ sectionOrder μ 2) (h5 : 4 ≤ sectionOrder μ 5) : False := by
  have hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 36 :=
    (card_filter_le _ _).trans (show triangleGrid.card ≤ 36 by decide +kernel)
  have hb := Priced.budget hij hj hn hf hd (by decide) hz hm hs
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN (by omega)
  have he : Priced.profile 18 μ = ⟨18,4,5,5,6⟩ ∨
      Priced.profile 18 μ = ⟨18,5,5,5,6⟩ := by
    clear * - h0 h1 h2 h5 hb
    unfold occupiedCost at hb
    simp [Priced.profile]
    by_cases ha : sectionOrder μ 5 = 4
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  rcases he with he|he <;> rw [he] at h
  · exact complete4556 hu h
  · exact complete5556 hu h

theorem no_eighteen_5646_all
    (h0 : 4 ≤ sectionOrder μ 0) (h1 : 6 ≤ sectionOrder μ 1)
    (h2 : 6 ≤ sectionOrder μ 2) (h5 : 5 ≤ sectionOrder μ 5) : False := by
  have hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 36 :=
    (card_filter_le _ _).trans (show triangleGrid.card ≤ 36 by decide +kernel)
  have hb := Priced.budget hij hj hn hf hd (by decide) hz hm hs
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN (by omega)
  have he : Priced.profile 18 μ = ⟨18,5,6,4,6⟩ := by
    clear * - h0 h1 h2 h5 hb
    unfold occupiedCost at hb
    simp [Priced.profile]
    omega
  rw [he] at h
  exact complete5646 hu h

end Erdos699.Peaks.Eight.Quint.Geo
