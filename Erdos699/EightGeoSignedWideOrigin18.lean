module

public import Erdos699.EightGenusExtract
public import Erdos699.EightGeoSignedWideCover18R7383
import Mathlib.Tactic.ClearExcept

/-! # Excluding the 7383 order pattern on all 36 grid points -/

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

theorem no_eighteen_7383_all
    (h0 : 8 ≤ sectionOrder μ 0) (h1 : 3 ≤ sectionOrder μ 1)
    (h2 : 3 ≤ sectionOrder μ 2) (h5 : 7 ≤ sectionOrder μ 5) : False := by
  have hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 36 :=
    (card_filter_le _ _).trans (show triangleGrid.card ≤ 36 by decide +kernel)
  have hb := Priced.budget hij hj hn hf hd (by decide) hz hm hs
  obtain ⟨ν,u,v,hu,h⟩ := Priced.ordered hij hj hn hf hd (by decide) hz hm hs hN (by omega)
  have he : Priced.profile 18 μ = ⟨18,7,3,8,3⟩ := by
    clear * - h0 h1 h2 h5 hb
    unfold occupiedCost at hb
    simp [Priced.profile]
    omega
  rw [he] at h
  exact complete7383 hu h

end Erdos699.Peaks.Eight.Quint.Geo
