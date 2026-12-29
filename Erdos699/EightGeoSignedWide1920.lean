module

public import Erdos699.EightGenusExtract
public import Erdos699.EightGeoSignedWide19R5656
public import Erdos699.EightGeoSignedWide19R6565
public import Erdos699.EightGeoSignedWide19R7483
public import Erdos699.EightGeoSignedWide19R5746
public import Erdos699.EightGeoSignedWide20R7484
public import Erdos699.EightGeoSignedWide20R6747
public import Erdos699.EightGeoSignedWide20R5756

/-! # The final four degree nineteen and three degree twenty profiles -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000

variable {n j : ℕ} {μ : GridPt → ℕ} {F : Biv}
    (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F)

section
variable (hd : F.totalDegree = 19) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ q : GridPt, ∀ e : Exp2, e 0 + e 1 < μ q → (shiftAt (center q) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 19)
include hij hj hn hf hd hz hm hs

theorem no_nineteen_5656_all
    (he : Priced.profile 19 μ = ⟨19,5,6,5,6⟩) : False := by
  have hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 36 :=
    (card_filter_le _ _).trans (show triangleGrid.card ≤ 36 by decide +kernel)
  have h0 : 3 ≤ sectionOrder μ 0 := by
    simp [Priced.profile] at he
    omega
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN h0
  rw [he] at h
  exact Priced.Full19.complete5656 hu h

theorem no_nineteen_6565_all
    (he : Priced.profile 19 μ = ⟨19,6,5,6,5⟩) : False := by
  have hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 36 :=
    (card_filter_le _ _).trans (show triangleGrid.card ≤ 36 by decide +kernel)
  have h0 : 3 ≤ sectionOrder μ 0 := by
    simp [Priced.profile] at he
    omega
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN h0
  rw [he] at h
  exact Priced.Full19.complete6565 hu h

theorem no_nineteen_7483_all
    (he : Priced.profile 19 μ = ⟨19,7,4,8,3⟩) : False := by
  have hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 36 :=
    (card_filter_le _ _).trans (show triangleGrid.card ≤ 36 by decide +kernel)
  have h0 : 3 ≤ sectionOrder μ 0 := by
    simp [Priced.profile] at he
    omega
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN h0
  rw [he] at h
  exact Priced.Full19.complete7483 hu h

theorem no_nineteen_5746_all
    (he : Priced.profile 19 μ = ⟨19,5,7,4,6⟩) : False := by
  have hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 36 :=
    (card_filter_le _ _).trans (show triangleGrid.card ≤ 36 by decide +kernel)
  have h0 : 3 ≤ sectionOrder μ 0 := by
    simp [Priced.profile] at he
    omega
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN h0
  rw [he] at h
  exact Priced.Full19.complete5746 hu h

end

section
variable (hd : F.totalDegree = 20) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ q : GridPt, ∀ e : Exp2, e 0 + e 1 < μ q → (shiftAt (center q) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 20)
include hij hj hn hf hd hz hm hs

theorem no_twenty_7484_all
    (he : Priced.profile 20 μ = ⟨20,7,4,8,4⟩) : False := by
  have hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 36 :=
    (card_filter_le _ _).trans (show triangleGrid.card ≤ 36 by decide +kernel)
  have h0 : 3 ≤ sectionOrder μ 0 := by
    simp [Priced.profile] at he
    omega
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN h0
  rw [he] at h
  exact Priced.Full20.complete7484 hu h

theorem no_twenty_6747_all
    (he : Priced.profile 20 μ = ⟨20,6,7,4,7⟩) : False := by
  have hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 36 :=
    (card_filter_le _ _).trans (show triangleGrid.card ≤ 36 by decide +kernel)
  have h0 : 3 ≤ sectionOrder μ 0 := by
    simp [Priced.profile] at he
    omega
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN h0
  rw [he] at h
  exact Priced.Full20.complete6747 hu h

theorem no_twenty_5756_all
    (he : Priced.profile 20 μ = ⟨20,5,7,5,6⟩) : False := by
  have hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 36 :=
    (card_filter_le _ _).trans (show triangleGrid.card ≤ 36 by decide +kernel)
  have h0 : 3 ≤ sectionOrder μ 0 := by
    simp [Priced.profile] at he
    omega
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN h0
  rw [he] at h
  exact Priced.Full20.complete5756 hu h

end

end Erdos699.Peaks.Eight.Quint.Geo
