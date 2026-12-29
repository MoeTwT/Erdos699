module

public import Erdos699.EightGenusExtract
public import Erdos699.EightGenusUniformSmall0
public import Erdos699.EightGenusUniformRight1
public import Erdos699.EightGenusUniformLeft2
public import Erdos699.EightGenusSeventeenAll
import Mathlib.Tactic.ClearExcept

/-!
# Exclusion in degree seventeen without a bound on the number of marked points

The degree 87 intersection estimate forces the row orders to be exact,
with a possible increase of one on row five in two cases. The certificates
cover all compatible pairs of axis deficits, up to reflection.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset Priced SignedMoment
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000

variable {n j : ℕ} {μ : GridPt → ℕ} {F : Biv}
    (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = 17) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ q : GridPt, ∀ e : Exp2, e 0 + e 1 < μ q → (shiftAt (center q) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 17)
include hij hj hn hf hd hz hm hs

theorem no_seventeen_5636_all
    (h0 : 3 ≤ sectionOrder μ 0) (h1 : 6 ≤ sectionOrder μ 1)
    (h2 : 6 ≤ sectionOrder μ 2) (h5 : 5 ≤ sectionOrder μ 5) : False := by
  have hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 36 :=
    (card_filter_le _ _).trans (show triangleGrid.card ≤ 36 by decide +kernel)
  have hb := Priced.budget hij hj hn hf hd (by decide) hz hm hs
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN (by omega)
  have he : Priced.profile 17 μ = ⟨17,5,6,3,6⟩ ∨
      Priced.profile 17 μ = ⟨17,6,6,3,6⟩ := by
    clear * - h0 h1 h2 h5 hb
    unfold occupiedCost at hb
    simp [Priced.profile]
    by_cases ha : sectionOrder μ 5 = 5
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  rcases he with he|he <;> rw [he] at h
  · exact Priced.Uniform.complete5636 hu h
  · exact Priced.Uniform.complete6636 hu h

theorem no_seventeen_5645_all
    (h0 : 4 ≤ sectionOrder μ 0) (h1 : 6 ≤ sectionOrder μ 1)
    (h2 : 5 ≤ sectionOrder μ 2) (h5 : 5 ≤ sectionOrder μ 5) : False := by
  have hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 36 :=
    (card_filter_le _ _).trans (show triangleGrid.card ≤ 36 by decide +kernel)
  have hb := Priced.budget hij hj hn hf hd (by decide) hz hm hs
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN (by omega)
  have he : Priced.profile 17 μ = ⟨17,5,6,4,5⟩ := by
    clear * - h0 h1 h2 h5 hb
    unfold occupiedCost at hb
    simp [Priced.profile]
    omega
  rw [he] at h
  exact Priced.Uniform.complete5645 hu h

theorem no_seventeen_6373_all
    (h0 : 7 ≤ sectionOrder μ 0) (h1 : 3 ≤ sectionOrder μ 1)
    (h2 : 3 ≤ sectionOrder μ 2) (h5 : 6 ≤ sectionOrder μ 5) : False := by
  have hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 36 :=
    (card_filter_le _ _).trans (show triangleGrid.card ≤ 36 by decide +kernel)
  have hb := Priced.budget hij hj hn hf hd (by decide) hz hm hs
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN (by omega)
  have he : Priced.profile 17 μ = ⟨17,6,3,7,3⟩ ∨
      Priced.profile 17 μ = ⟨17,7,3,7,3⟩ := by
    clear * - h0 h1 h2 h5 hb
    unfold occupiedCost at hb
    simp [Priced.profile]
    by_cases ha : sectionOrder μ 5 = 6
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  rcases he with he|he <;> rw [he] at h
  · exact Priced.Uniform.complete6373 hu h
  · exact Priced.Uniform.complete7373 hu h

end Erdos699.Peaks.Eight.Quint.Geo
