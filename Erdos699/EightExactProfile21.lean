module

public import Erdos699.EightExtendedSections
public import Erdos699.EightExtendedCases
public import Erdos699.EightGeoSignedSphereChart
public import Erdos699.EightGenusExtract

/-! # Nine exact order vectors and the orientation of the crossing tests -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Extended
open Finset MvPolynomial Nine Priced
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

theorem exact21 {m : Quad} (h : Orders 21 m)
    (h₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*21) :
    m = ⟨5,6,6,7⟩ ∨
    m = ⟨5,7,5,7⟩ ∨
    m = ⟨6,8,4,7⟩ ∨
    m = ⟨7,4,9,4⟩ ∨
    m = ⟨7,6,6,6⟩ ∨
    m = ⟨7,7,5,6⟩ ∨
    m = ⟨8,4,9,3⟩ ∨
    m = ⟨6,6,6,6⟩ ∨
    m = ⟨6,7,5,6⟩ := by
  obtain ⟨a,b,c,d⟩ := m
  simp only [Orders, Quad.LE, Quad.mk.injEq] at h ⊢
  dsimp only at h₁
  rcases h with h|h|h|h|h|h|h
  · refine Or.inl ?_; omega
  · refine Or.inr (Or.inl ?_); omega
  · by_cases h6 : a = 6
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))); omega
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))); omega
  · by_cases h6 : a = 6
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_)))))))); omega
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))); omega
  · refine Or.inr (Or.inr (Or.inl ?_)); omega
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_))); omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))); omega

theorem oriented {μ : GridPt → ℕ} {F : Biv} {n j : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = 21) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 21) (h0 : 3 ≤ sectionOrder μ 0) :
    ∃ (ν : GridPt → ℕ) (u v : Loss), u.code ≤ v.code ∧
      Conditions 36 ν (profile 21 μ) u v ∧ Full18.Possible 21 ν := by
  have hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 36 :=
    (card_filter_le _ _).trans (show triangleGrid.card ≤ 36 by decide +kernel)
  have hc := conditions hij hj hn hf hd (by decide) hz hm hs hN h0
  have hp := Full18.possible_flip hf hd (by decide) hm (hs 3 (by decide))
  rcases le_total (Priced.loss 21 μ false).code (Priced.loss 21 μ true).code with h|h
  · exact ⟨_,_,_,h,hc false,hp false⟩
  · exact ⟨_,_,_,h,hc true,hp true⟩

end Erdos699.Peaks.Eight.Quint.Geo.High.Extended
