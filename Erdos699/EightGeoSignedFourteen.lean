module

public import Erdos699.EightGeoSignedMoment

/-!
# The order vector (3,4,4,5) in degree fourteen

The slack of three in the interpolation bound is too small to lose even
one unit on any of the eight axes. The first moments then yield a multiple
of ten strictly between 910 and 920.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset Twelve SignedMoment
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000

variable {μ : GridPt → ℕ} {F : Biv} {n j : ℕ}

private theorem budget14 (hf : Prime F) (hd : F.totalDegree = 14)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hc : cost μ ≤ 14*87) (hs : FullRows (sectionOrder μ) 14)
    (h0 : sectionOrder μ 0 = 4) (h1 : sectionOrder μ 1 = 4)
    (h2 : sectionOrder μ 2 = 5) (h5 : sectionOrder μ 5 = 3) :
    (∀ side i, i ≤ 3 → mass μ side i = 14) ∧
    μ (7,0) = 0 ∧ μ (7,7) = 0 ∧ tail μ = 13 := by
  have hm' (side : Bool) (i : ℕ) : mass μ side i ≤ 14 :=
    Wide.line_order_le hf hd (by decide) _ _ _ _ (part_jets hm side i)
  have ha := cost_identity μ
  have hb := tail_identity μ
  rw [h0,h1,h2,hs 3 (by decide),hs 4 (by decide),h5,hs 6 (by decide),hs 7 (by decide)] at ha hb
  have h00 := hm' false 0
  have h01 := hm' false 1
  have h02 := hm' false 2
  have h03 := hm' false 3
  have h10 := hm' true 0
  have h11 := hm' true 1
  have h12 := hm' true 2
  have h13 := hm' true 3
  refine ⟨?_,by omega⟩
  intro side i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
    cases side <;> omega

theorem no_fourteen_3445 (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = 14) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 14)
    (h0 : sectionOrder μ 0 = 4) (h1 : sectionOrder μ 1 = 4)
    (h2 : sectionOrder μ 2 = 5) (h5 : sectionOrder μ 5 = 3) : False := by
  have hc := SignedMoment.cost_le hij hj hn hf hd (by decide) hz hm
  obtain ⟨ha,he,he',ht⟩ := budget14 hf hd hm hc hs h0 h1 h2 h5
  obtain ⟨h6,h7⟩ := SignedMoment.lower hf hd (by decide) hm hs ha (by omega) he he'
  have hw := moment_identity μ
  rw [total_eq hf hd (by decide) hm false (ha false),total_eq hf hd (by decide) hm true (ha true),
    h1,h2,hs 3 (by decide),hs 4 (by decide),h5,hs 6 (by decide),hs 7 (by decide)] at hw
  rw [tails] at ht
  clear * - ht h6 h7 hw
  omega

end Erdos699.Peaks.Eight.Quint.Geo
