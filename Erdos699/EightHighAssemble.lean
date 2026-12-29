module

public import Erdos699.EightHighScan

/-! # Combining the geometric checks for twenty-four marks -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset Nine
set_option Elab.async false
set_option maxHeartbeats 1200000

namespace High

def AllExcluded (d : ℕ) : Prop :=
  ∀ v ∈ targets d, ∀ s ∈ shapes d v, Excluded d v s

theorem conclude
    (h : ∀ d ∈ upperDegrees, AllExcluded d)
    {F : Biv} {μ : GridPt → ℕ} {P : Finset GridPt}
    (hf : Prime F) (hlo : 14 ≤ F.totalDegree)
    (hp : P.card = 24) (hs : ∀ p ∈ P, p.1 < 8 ∧ p.2 ≤ p.1)
    (hz : ∀ p, p ∉ P → μ p = 0)
    (hm : ∀ p, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hfree : FullRows (sectionOrder μ) F.totalDegree)
    (hocc : HighOrders F.totalDegree
      ⟨sectionOrder μ 5,sectionOrder μ 1,sectionOrder μ 0,sectionOrder μ 2⟩) : False := by
  obtain ⟨hd,v,hv,ho⟩ := get_target hlo hocc
  obtain ⟨w,hw⟩ := configure hf rfl hd hv hp hs hz hm hfree ho
  obtain ⟨s,hz',hc⟩ := assign hd hv hw
  exact h _ hd v hv s hz' w hw hc

theorem collect
    (h14 : AllExcluded 14) (h15 : AllExcluded 15) (h16 : AllExcluded 16)
    (h17 : AllExcluded 17) (h18 : AllExcluded 18) (h19 : AllExcluded 19)
    (h20 : AllExcluded 20) : ∀ d ∈ upperDegrees, AllExcluded d := by
  intro d hd v hv s hz
  simp only [upperDegrees,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h14 v hv s hz
  · exact h15 v hv s hz
  · exact h16 v hv s hz
  · exact h17 v hv s hz
  · exact h18 v hv s hz
  · exact h19 v hv s hz
  · exact h20 v hv s hz

end High

end Erdos699.Peaks.Eight.Quint.Geo
