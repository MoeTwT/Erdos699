module

public import Erdos699.EightContactIntersection
public import Erdos699.EightEarlyFlatThreePoly87AR0
public import Erdos699.EightEarlyTrimSevenPoly118Data

/-!
# Integer restrictions on the four occupied rows

A saturated section on each of the four free rows accounts for
185 of the 261 units in the first bound and 288 of 404 in the second.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset

set_option Elab.async false
set_option maxHeartbeats 1800000

def FullRows (s : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ t ∈ ({3,4,6,7} : Finset ℕ), s t = d

def RowTest (m : ℕ → ℕ) (D : ℕ) (v : Fin 2 → ℤ) : Prop :=
  ∃ G : Biv, G.totalDegree ≤ D ∧ eval v G ≠ 0 ∧
    ∀ p : GridPt, p.1 < 8 → p.2 ≤ p.1 → ∀ e : Exp2, e 0 + e 1 < m p.1 →
      (shiftAt (center p) G).coeff e = 0

variable {F : Biv} {μ : GridPt → ℕ} {v : Fin 2 → ℤ}
    (hf : Prime F) (hd : 0 < F.totalDegree) (hz : eval v F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) F.totalDegree)

include hf hd hz hm hs

theorem cut87 (ht : RowTest FlatThree.P87.m 261 v) :
    33 * sectionOrder μ 5 + 77 * sectionOrder μ 1 + 91 * sectionOrder μ 0 +
      58 * sectionOrder μ 2 ≤ 76 * F.totalDegree := by
  obtain ⟨G,hg,hn,hk⟩ := ht
  have h := row_bound hf hd hg hz hn hm hk
  have he : (∑ t ∈ range 8, FlatThree.P87.m t * sectionOrder μ t) =
      91 * sectionOrder μ 0 + 77 * sectionOrder μ 1 + 58 * sectionOrder μ 2 +
      65 * sectionOrder μ 3 + 52 * sectionOrder μ 4 + 33 * sectionOrder μ 5 +
      37 * sectionOrder μ 6 + 31 * sectionOrder μ 7 := by
    simp only [sum_range_succ,range_zero,sum_empty,zero_add]
    rfl
  rw [he,hs 3 (by decide),hs 4 (by decide),hs 6 (by decide),hs 7 (by decide)] at h
  omega

theorem cut118 (ht : RowTest TrimSeven.P118.m 404 v) :
    55 * sectionOrder μ 5 + 116 * sectionOrder μ 1 + 110 * sectionOrder μ 0 +
      101 * sectionOrder μ 2 ≤ 116 * F.totalDegree := by
  obtain ⟨G,hg,hn,hk⟩ := ht
  have h := row_bound hf hd hg hz hn hm hk
  have he : (∑ t ∈ range 8, TrimSeven.P118.m t * sectionOrder μ t) =
      110 * sectionOrder μ 0 + 116 * sectionOrder μ 1 + 101 * sectionOrder μ 2 +
      101 * sectionOrder μ 3 + 80 * sectionOrder μ 4 + 55 * sectionOrder μ 5 +
      57 * sectionOrder μ 6 + 50 * sectionOrder μ 7 := by
    simp only [sum_range_succ,range_zero,sum_empty,zero_add]
    rfl
  rw [he,hs 3 (by decide),hs 4 (by decide),hs 6 (by decide),hs 7 (by decide)] at h
  omega

end Erdos699.Peaks.Eight.Quint.Geo
