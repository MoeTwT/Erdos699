module

public import Erdos699.EightThirdCert21
public import Erdos699.EightThirdCert22
public import Erdos699.EightThirdCert23
public import Erdos699.EightThirdCert24
public import Erdos699.EightThirdCert25
public import Erdos699.EightThirdCert26
public import Erdos699.EightThirdCert27

/-!
# Every position on the third row must occur

Reflect the missing position to index two or three. The lower bounds on
the four occupied rows and the transverse line conditions then give
the contradiction checked in each of the seven degrees.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset CutGrid
set_option Elab.async false
set_option maxHeartbeats 2400000

namespace Third

private theorem cases_by_degree {μ : GridPt → ℕ} {d i : ℕ} (hlo : 21 ≤ d) (hhi : d ≤ 27)
    (hi : i = 2 ∨ i = 3) (h : Frame d i μ)
    (hm : High.Extended.Orders d (orders μ)) : False := by
  have hd : d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 25 ∨ d = 26 ∨ d = 27 := by omega
  rcases hi with rfl | rfl <;> rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact reject21_2 h hm
  · exact reject22_2 h hm
  · exact reject23_2 h hm
  · exact reject24_2 h hm
  · exact reject25_2 h hm
  · exact reject26_2 h hm
  · exact reject27_2 h hm
  · exact reject21_3 h hm
  · exact reject22_3 h hm
  · exact reject23_3 h hm
  · exact reject24_3 h hm
  · exact reject25_3 h hm
  · exact reject26_3 h hm
  · exact reject27_3 h hm

end Third

theorem no_central_three {F : Biv} {μ : GridPt → ℕ} {n j d : ℕ}
    (hij : 8 < j) (hf : Prime F) (hd : F.totalDegree = d) (hlo : 21 ≤ d) (hhi : d ≤ 27)
    (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) d)
    (horders : High.Extended.Orders d ⟨sectionOrder μ 5,sectionOrder μ 1,
      sectionOrder μ 0,sectionOrder μ 2⟩)
    (hc : ∃ s ∈ range 4, μ (3,s) = 0) : False := by
  obtain ⟨side,i,hi,h0⟩ : ∃ side : Bool, ∃ i : ℕ, (i = 2 ∨ i = 3) ∧
      CutGrid.flip μ side (3,i) = 0 := by
    obtain ⟨s,hs',he⟩ := hc
    have ht := mem_range.mp hs'
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl|rfl|rfl|rfl
    · exact ⟨true,3,Or.inr rfl,he⟩
    · exact ⟨true,2,Or.inl rfl,he⟩
    · exact ⟨false,2,Or.inl rfl,he⟩
    · exact ⟨false,3,Or.inr rfl,he⟩
  have hv := vertical_flip (vertical hf hd (by omega) hm hs) hs side
  have hg := Priced.energy_flip hij hf hd (by omega) hz hm side
  have hw : FullRows (sectionOrder (CutGrid.flip μ side)) d := by
    intro t ht
    rw [flip_row μ side t (by simp at ht;omega)]
    exact hs t ht
  have ha : ∀ s, ∃ u, Priced.Parallel d (CutGrid.flip μ side) s u := by
    intro s
    have hl := Priced.loss_eq hf hd (by omega) hm (dir side s)
    exact ⟨_,Priced.parallel_flip side s (Priced.parallel hf hd (by omega) hm _ _ hl)⟩
  refine Third.cases_by_degree hlo hhi hi ⟨hw,hv,ha,hg,h0,by omega⟩ ?_
  rw [Third.orders,flip_row μ side 5 (by decide),flip_row μ side 1 (by decide),
    flip_row μ side 0 (by decide),flip_row μ side 2 (by decide)]
  exact horders

end Erdos699.Peaks.Eight.Quint.Geo
