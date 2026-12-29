module

public import Erdos699.EightGeoSignedExtract16
public import Erdos699.EightGeoSignedLosses
public import Erdos699.EightHighOrders
public import Erdos699.EightLongLimit

/-!
# Exact occupied row orders in degree sixteen

The unused budget after the five lower bounds is at most 56. Thus
only row five can increase, and it can increase by at most one.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.Sixteen
open Nine SignedMoment CutGrid MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000

theorem classify {μ : GridPt → ℕ} (ho : HighOrders 16 (occupiedOrders μ))
    (hb : occupiedCost μ ≤ 76*16) :
    profile μ = ⟨16,4,5,4,5⟩ ∨ profile μ = ⟨16,5,5,4,5⟩ ∨
    profile μ = ⟨16,4,5,5,4⟩ ∨ profile μ = ⟨16,5,3,7,3⟩ ∨
    profile μ = ⟨16,5,4,5,4⟩ ∨ profile μ = ⟨16,6,4,5,4⟩ ∨
    profile μ = ⟨16,5,6,3,5⟩ := by
  simp only [HighOrders,occupiedOrders,Quad.LE] at ho
  simp [profile]
  unfold occupiedCost at hb
  rcases ho with h|h|h|h|h
  · by_cases h5 : sectionOrder μ 5 = 4
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · by_cases h5 : sectionOrder μ 5 = 5
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))

theorem exclude {μ : GridPt → ℕ} {F : Biv} {n j : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = 16) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 16)
    (ho : HighOrders 16 (occupiedOrders μ))
    (a : Complete ⟨16,4,5,4,5⟩) (b : Complete ⟨16,5,5,4,5⟩)
    (c : Complete ⟨16,4,5,5,4⟩) (e : Complete ⟨16,5,3,7,3⟩)
    (f : Complete ⟨16,5,4,5,4⟩) (g : Complete ⟨16,6,4,5,4⟩)
    (k : Complete ⟨16,5,6,3,5⟩) : False := by
  have hb := Sixteen.budget hij hj hn hf hd hz hm hs
  have ht := classify ho (by omega)
  have h0 : 3 ≤ sectionOrder μ 0 := by
    simp only [HighOrders,occupiedOrders,Quad.LE] at ho
    omega
  obtain ⟨ν,u,v,hu,h⟩ := Sixteen.ordered hij hj hn hf hd hz hm hs h0
  rcases ht with he|he|he|he|he|he|he <;> rw [he] at h
  · exact a hu h
  · exact b hu h
  · exact c hu h
  · exact e hu h
  · exact f hu h
  · exact g hu h
  · exact k hu h

end Erdos699.Peaks.Eight.Quint.Geo.Sixteen
