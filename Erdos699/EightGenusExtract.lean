module

public import Erdos699.EightGenusProfiles

/-! # Extracting the order conditions of a degree at least three equation -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced
open MvPolynomial Finset Twelve SignedMoment CutGrid
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000

def profile (d : ℕ) (μ : GridPt → ℕ) : Pattern :=
  ⟨d,sectionOrder μ 5,sectionOrder μ 1,sectionOrder μ 0,sectionOrder μ 2⟩

def loss (d : ℕ) (μ : GridPt → ℕ) (s : Bool) : Loss :=
  ⟨d - mass μ s 0,d - mass μ s 1,d - mass μ s 2,d - mass μ s 3⟩

variable {μ : GridPt → ℕ} {F : Biv} {n j d N : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = d) (hd3 : 3 ≤ d) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) d)
include hf hd hd3 hm

theorem loss_eq (s : Bool) (i : ℕ) (hi : i ≤ 3) :
    mass μ s i + (loss d μ s).atLine i = d := by
  have hle : mass μ s i ≤ d :=
    Wide.line_order_le hf hd (by omega) _ _ _ _ (part_jets hm s i)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [Loss.atLine,loss] <;> omega

include hij hj hn hz hs
theorem budget :
    occupiedCost μ + endpointCost μ + (loss d μ false).cost + (loss d μ true).cost ≤ 76*d := by
  have hb := SignedMoment.cost_le hij hj hn hf hd (by omega) hz hm
  have he := cost_identity μ
  rw [hs 3 (by decide),hs 4 (by decide),hs 6 (by decide),hs 7 (by decide)] at he
  have h00 := loss_eq hf hd hd3 hm false 0 (by decide)
  have h01 := loss_eq hf hd hd3 hm false 1 (by decide)
  have h02 := loss_eq hf hd hd3 hm false 2 (by decide)
  have h03 := loss_eq hf hd hd3 hm false 3 (by decide)
  have h10 := loss_eq hf hd hd3 hm true 0 (by decide)
  have h11 := loss_eq hf hd hd3 hm true 1 (by decide)
  have h12 := loss_eq hf hd hd3 hm true 2 (by decide)
  have h13 := loss_eq hf hd hd3 hm true 3 (by decide)
  simp only [Loss.atLine] at h00 h01 h02 h03 h10 h11 h12 h13
  unfold occupiedCost endpointCost Loss.cost
  clear * - h00 h01 h02 h03 h10 h11 h12 h13 hb he
  omega

variable (hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ N)
include hN
theorem conditions (h0 : 3 ≤ sectionOrder μ 0) (s : Bool) :
    Conditions N (CutGrid.flip μ s) (profile d μ) (loss d μ s) (loss d μ (!s)) := by
  have hh (b : Bool) : sideGap (loss d μ s) (loss d μ (!s)) b = loss d μ (dir s b) := by
    cases b <;> rfl
  refine ⟨?_,vertical_flip (CutGrid.vertical hf hd (by omega) hm hs) hs s,
    ?_,?_,energy_flip hij hf hd hd3 hz hm s,(support_flip s).le.trans hN,?_⟩
  · intro t ht
    rw [flip_row μ s t ht]
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rfl
    · rfl
    · rfl
    · exact hs 3 (by decide)
    · exact hs 4 (by decide)
    · rfl
    · exact hs 6 (by decide)
    · exact hs 7 (by decide)
  · intro b
    rw [hh]
    exact parallel_flip s b (parallel hf hd hd3 hm (dir s b) _ (loss_eq hf hd hd3 hm _))
  · have h := budget hij hj hn hf hd hd3 hz hm hs
    cases s <;> simp [CutGrid.flip,coord,endpointCost,occupiedCost,profile,Pattern.w] at h ⊢ <;> omega
  · intro b t i ht hi hne h1 h2
    rw [hh] at h1 h2
    rw [flip_entry μ s b (by decide : 0 ≤ 7),
      flip_entry μ s b (show i ≤ t by simp at ht; omega),
      flip_entry μ s (!b) (by decide : 0 ≤ 7)]
    have e : dir s (!b) = !(dir s b) := by cases s <;> cases b <;> rfl
    rw [e]
    have ha : mass μ (dir s b) 0 = d := by
      have he := loss_eq hf hd hd3 hm (dir s b) 0 (by decide)
      simpa only [Loss.atLine,h1,add_zero] using he
    have hb : mass μ (dir s b) i = d := by
      have he := loss_eq hf hd hd3 hm (dir s b) i (by omega)
      simpa only [h2,add_zero] using he
    by_cases he : μ (7,0) + μ (7,7) ≤ 2
    · have := crossing_lower hf hd (by omega) hm hs h0 he (dir s b) t i ht hi hne ha hb
      omega
    · cases dir s b <;> simp [coord] <;> omega

theorem ordered (h0 : 3 ≤ sectionOrder μ 0) :
    ∃ (ν : GridPt → ℕ) (u v : Loss), u.code ≤ v.code ∧ Conditions N ν (profile d μ) u v := by
  have f := conditions hij hj hn hf hd hd3 hz hm hs hN h0
  rcases le_total (loss d μ false).code (loss d μ true).code with h|h
  · exact ⟨_,_,_,h,f false⟩
  · exact ⟨_,_,_,h,f true⟩

end Erdos699.Peaks.Eight.Quint.Geo.Priced
