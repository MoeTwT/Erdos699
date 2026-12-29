module

public import Erdos699.EightActiveD21P0
public import Erdos699.EightActiveD21P1
public import Erdos699.EightActiveD21P2
public import Erdos699.EightActiveD22P0
public import Erdos699.EightActiveD22P1
public import Erdos699.EightActiveD22P2
public import Erdos699.EightActiveD22P3
public import Erdos699.EightActiveD23P0
public import Erdos699.EightActiveD23P1
public import Erdos699.EightActiveD23P2
public import Erdos699.EightActiveD24P0
public import Erdos699.EightActiveD25P0
public import Erdos699.EightActiveD26P0
public import Erdos699.EightActiveD27P0
public import Erdos699.EightExtendedCases
public import Erdos699.EightExtendedSections
public import Erdos699.EightCentralFactor

/-!
# The twenty-five point bound in degrees twenty-one to twenty-seven

Reflect first to place at least half of the active entries on row five
on the left. In each degree apply the joint order and support bounds
to the minimal alternatives for the four occupied sections.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset CutGrid ShortSpan Solo
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2000000000

namespace ActiveGrid

private theorem cases_by_degree {μ : GridPt → ℕ} {d : ℕ} (hlo : 21 ≤ d) (hhi : d ≤ 27)
    (h : Frame d μ) (hm : High.Extended.Orders d (Third.orders μ)) : False := by
  have hd : d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 25 ∨ d = 26 ∨ d = 27 := by omega
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [High.Extended.Orders] at hm
    rcases hm with hm|hm|hm|hm|hm|hm|hm
    · exact a21_0_reject h hm
    · exact a21_1_reject h hm
    · exact a21_2_reject h hm
    · exact a21_3_reject h hm
    · exact a21_4_reject h hm
    · exact a21_5_reject h hm
    · exact a21_6_reject h hm
  · simp only [High.Extended.Orders] at hm
    rcases hm with hm|hm|hm|hm|hm|hm
    · exact a22_0_reject h hm
    · exact a22_1_reject h hm
    · exact a22_2_reject h hm
    · exact a22_3_reject h hm
    · exact a22_4_reject h hm
    · exact a22_5_reject h hm
  · simp only [High.Extended.Orders] at hm
    rcases hm with hm|hm|hm|hm|hm|hm|hm
    · exact a23_0_reject h hm
    · exact a23_1_reject h hm
    · exact a23_2_reject h hm
    · exact a23_3_reject h hm
    · exact a23_4_reject h hm
    · exact a23_5_reject h hm
    · exact a23_6_reject h hm
  · simp only [High.Extended.Orders] at hm
    rcases hm with hm|hm|hm|hm|hm|hm|hm
    · exact a24_0_reject h hm
    · exact a24_1_reject h hm
    · exact a24_2_reject h hm
    · exact a24_3_reject h hm
    · exact a24_4_reject h hm
    · exact a24_5_reject h hm
    · exact a24_6_reject h hm
  · simp only [High.Extended.Orders] at hm
    rcases hm with hm|hm|hm|hm|hm|hm|hm|hm|hm
    · exact a25_0_reject h hm
    · exact a25_1_reject h hm
    · exact a25_2_reject h hm
    · exact a25_3_reject h hm
    · exact a25_4_reject h hm
    · exact a25_5_reject h hm
    · exact a25_6_reject h hm
    · exact a25_7_reject h hm
    · exact a25_8_reject h hm
  · simp only [High.Extended.Orders] at hm
    rcases hm with hm|hm|hm|hm|hm|hm|hm
    · exact a26_0_reject h hm
    · exact a26_1_reject h hm
    · exact a26_2_reject h hm
    · exact a26_3_reject h hm
    · exact a26_4_reject h hm
    · exact a26_5_reject h hm
    · exact a26_6_reject h hm
  · simp only [High.Extended.Orders] at hm
    rcases hm with hm|hm|hm|hm|hm|hm|hm|hm|hm
    · exact a27_0_reject h hm
    · exact a27_1_reject h hm
    · exact a27_2_reject h hm
    · exact a27_3_reject h hm
    · exact a27_4_reject h hm
    · exact a27_5_reject h hm
    · exact a27_6_reject h hm
    · exact a27_7_reject h hm
    · exact a27_8_reject h hm

end ActiveGrid

theorem no_active_twentyfive {F : Biv} {μ : GridPt → ℕ} {n j d : ℕ}
    (hij : 8 < j) (hf : Prime F) (hd : F.totalDegree = d) (hlo : 21 ≤ d) (hhi : d ≤ 27)
    (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) d)
    (horders : High.Extended.Orders d ⟨sectionOrder μ 5,sectionOrder μ 1,
      sectionOrder μ 0,sectionOrder μ 2⟩)
    (hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 25) : False := by
  obtain ⟨side,horient⟩ : ∃ side : Bool,
      ActiveGrid.other (CutGrid.flip μ side) ≤ ActiveGrid.half (CutGrid.flip μ side) := by
    rcases le_total (ActiveGrid.other μ) (ActiveGrid.half μ) with hu|hu
    · exact ⟨false,hu⟩
    refine ⟨true,?_⟩
    simp [ActiveGrid.other,ActiveGrid.half,CutGrid.flip,Twelve.coord] at hu ⊢
    omega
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
  refine ActiveGrid.cases_by_degree hlo hhi ⟨hw,hv,ha,hg,
    (Priced.support_flip side).le.trans hN,horient,hhi⟩ ?_
  rw [Third.orders,flip_row μ side 5 (by decide),flip_row μ side 1 (by decide),
    flip_row μ side 0 (by decide),flip_row μ side 2 (by decide)]
  exact horders

namespace High

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hc : strongCount n j ≤ 25)
include hij hj hbad hr hc

theorem no_prime_at_25 {F : Biv}
    (hf : Prime F) (lo : 10 ≤ F.totalDegree) (hi : F.totalDegree ≤ 27)
    (hb : ∀ e, (F.coeff e).natAbs ≤ 2^4000) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0) : False := by
  obtain ⟨hl,μ,hm,hs,ho,hp,h₁,h₂⟩ := Extended.sections hij hj hbad hr hf lo hi hb hz
  apply no_active_twentyfive hij hf rfl hl hi hz hm hs
    (Extended.orders hij hj hbad hr hl hi hp h₁ h₂)
  refine le_trans (card_le_card ?_) ((points_card n j).le.trans hc)
  intro p h
  obtain ⟨hg,hpos⟩ := mem_filter.mp h
  obtain ⟨⟨t,s⟩,ht,rfl⟩ := mem_image.mp hg
  obtain ⟨ht',hs'⟩ := mem_sigma.mp ht
  refine mem_points.mpr ⟨mem_range.mp ht',?_⟩
  by_contra hh
  exact hpos.ne' (ho t (mem_range.mp ht') s hs' hh)

theorem cap29_at_25 (m : GridPt → ℕ)
    (ht : (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ 460) :
    (∑ p ∈ points n j, m p * TwentyThree.score n j p) ≤ 29000136 := by
  by_contra! h
  obtain ⟨F,hf,lo,hi,hb,hz⟩ :=
    Raised.twentyseven_of_score hij hj hbad hr (point_bounds hij hj hbad) ht h
  exact no_prime_at_25 hij hj hbad hr hc hf lo hi hb hz

end High
end Erdos699.Peaks.Eight.Quint.Geo
