module

public import Erdos699.EightGeoSignedExtract
public import Erdos699.EightGeoSignedCase4444
public import Erdos699.EightGeoSignedCase4544
public import Erdos699.EightGeoSignedCase5363

/-!
# Excluding the remaining order patterns in degrees fourteen and fifteen

The proof uses the row sums, the first two moments and the endpoint
constraints. It places no restriction on the number of marks.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial CutGrid
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 1000000

variable {μ : GridPt → ℕ} {F : Biv} {n j : ℕ}

theorem no_fourteen_4444 (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = 14) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ q : GridPt, ∀ e : Exp2, e 0 + e 1 < μ q → (shiftAt (center q) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 14)
    (h0 : 4 ≤ sectionOrder μ 0) (h1 : 4 ≤ sectionOrder μ 1)
    (h2 : 4 ≤ sectionOrder μ 2) (h5 : 4 ≤ sectionOrder μ 5) : False := by
  obtain ⟨ν,u,v,ho,h⟩ := ordered (p:=⟨14,4,4,4,4⟩)
    hij hj hn hf hd hz hm hs h0 h1 h2 h5 (by decide) (by decide) (by decide)
  have hc := h.cap
  have hw : u.cost + v.cost ≤ 28 := by
    simp only [Pattern.w] at hc
    omega
  rcases possibilities u v ho hw with ⟨rfl,hw'⟩ | ⟨rfl,hw'⟩
  · rcases hw' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact blocked4444_00000000 h
    · exact blocked4444_00000001 h
    · exact blocked4444_00000002 h
    · exact blocked4444_00000003 h
    · exact blocked4444_00000010 h
    · exact blocked4444_00000011 h
    · exact blocked4444_00000100 h
  · rcases hw' with rfl|rfl|rfl
    · exact blocked4444_00010001 h
    · exact blocked4444_00010002 h
    · exact blocked4444_00010010 h

theorem no_fifteen_4544 (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = 15) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ q : GridPt, ∀ e : Exp2, e 0 + e 1 < μ q → (shiftAt (center q) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 15)
    (h0 : 4 ≤ sectionOrder μ 0) (h1 : 5 ≤ sectionOrder μ 1)
    (h2 : 4 ≤ sectionOrder μ 2) (h5 : 4 ≤ sectionOrder μ 5) : False := by
  obtain ⟨ν,u,v,ho,h⟩ := ordered (p:=⟨15,4,5,4,4⟩)
    hij hj hn hf hd hz hm hs h0 h1 h2 h5 (by decide) (by decide) (by decide)
  have hc := h.cap
  have hw : u.cost + v.cost ≤ 28 := by
    simp only [Pattern.w] at hc
    omega
  rcases possibilities u v ho hw with ⟨rfl,hw'⟩ | ⟨rfl,hw'⟩
  · rcases hw' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact blocked4544_00000000 h
    · exact blocked4544_00000001 h
    · exact blocked4544_00000002 h
    · exact blocked4544_00000003 h
    · exact blocked4544_00000010 h
    · exact blocked4544_00000011 h
    · exact blocked4544_00000100 h
  · rcases hw' with rfl|rfl|rfl
    · exact blocked4544_00010001 h
    · exact blocked4544_00010002 h
    · exact blocked4544_00010010 h

theorem no_fifteen_5363 (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = 15) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ q : GridPt, ∀ e : Exp2, e 0 + e 1 < μ q → (shiftAt (center q) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 15)
    (h0 : 6 ≤ sectionOrder μ 0) (h1 : 3 ≤ sectionOrder μ 1)
    (h2 : 3 ≤ sectionOrder μ 2) (h5 : 5 ≤ sectionOrder μ 5) : False := by
  obtain ⟨ν,u,v,ho,h⟩ := ordered (p:=⟨15,5,3,6,3⟩)
    hij hj hn hf hd hz hm hs h0 h1 h2 h5 (by decide) (by decide) (by decide)
  have hc := h.cap
  have hw : u.cost + v.cost ≤ 28 := by
    simp only [Pattern.w] at hc
    omega
  rcases possibilities u v ho hw with ⟨rfl,hw'⟩ | ⟨rfl,hw'⟩
  · rcases hw' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact blocked5363_00000000 h
    · exact blocked5363_00000001 h
    · exact blocked5363_00000002 h
    · simp only [Pattern.w,Gap.cost] at hc
      omega
    · exact blocked5363_00000010 h
    · simp only [Pattern.w,Gap.cost] at hc
      omega
    · simp only [Pattern.w,Gap.cost] at hc
      omega
  · rcases hw' with rfl|rfl|rfl
    · exact blocked5363_00010001 h
    · simp only [Pattern.w,Gap.cost] at hc
      omega
    · simp only [Pattern.w,Gap.cost] at hc
      omega

end Erdos699.Peaks.Eight.Quint.Geo
