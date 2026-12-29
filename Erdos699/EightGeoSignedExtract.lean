module

public import Erdos699.EightGeoSignedFacts

/-! # Extracting paired deficits from the degree 87 intersection bound -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.CutGrid
open Finset MvPolynomial Twelve SignedMoment
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1000000

def Gap.code (u : Gap) := 100*u.a + 10*u.b + u.c

def missing (μ : GridPt → ℕ) (d : ℕ) (s : Bool) : Gap :=
  ⟨d - mass μ s 1, d - mass μ s 2, d - mass μ s 3⟩

variable {μ : GridPt → ℕ} {F : Biv} {p : Pattern} {n j : ℕ}

theorem data_of (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = p.d) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ q : GridPt, ∀ e : Exp2, e 0 + e 1 < μ q → (shiftAt (center q) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) p.d)
    (h0 : p.c ≤ sectionOrder μ 0) (h1 : p.b ≤ sectionOrder μ 1)
    (h2 : p.e ≤ sectionOrder μ 2) (h5 : p.a ≤ sectionOrder μ 5)
    (h3 : 3 ≤ p.d) (hc : 3 ≤ p.c) (hw : p.w ≤ 28) (side : Bool) :
    Data (flip μ side) p (missing μ p.d side) (missing μ p.d (!side)) := by
  have hd2 : 2 ≤ p.d := by omega
  have hm' (s : Bool) (i : ℕ) : mass μ s i ≤ p.d :=
    Wide.line_order_le hf hd hd2 _ _ _ _ (part_jets hm s i)
  have hbudget : sectionOrder μ 0 = p.c ∧ sectionOrder μ 1 = p.b ∧
      sectionOrder μ 2 = p.e ∧ sectionOrder μ 5 = p.a ∧
      mass μ false 0 = p.d ∧ mass μ true 0 = p.d ∧
      endpointCost μ + (missing μ p.d false).cost + (missing μ p.d true).cost ≤ p.w := by
    have hb := SignedMoment.cost_le hij hj hn hf hd hd2 hz hm
    have he := cost_identity μ
    rw [hs 3 (by decide),hs 4 (by decide),hs 6 (by decide),hs 7 (by decide)] at he
    have h00 := hm' false 0
    have h01 := hm' false 1
    have h02 := hm' false 2
    have h03 := hm' false 3
    have h10 := hm' true 0
    have h11 := hm' true 1
    have h12 := hm' true 2
    have h13 := hm' true 3
    unfold Pattern.w at hw ⊢
    simp only [endpointCost,missing,Gap.cost]
    clear * - hb he h00 h01 h02 h03 h10 h11 h12 h13 hw h0 h1 h2 h5
    omega
  obtain ⟨e0,e1,e2,e5,hx,hy,hcap⟩ := hbudget
  have ha (s : Bool) (i : ℕ) (hi : i ≤ 3) :
      mass μ s i + (missing μ p.d s).atLine i = p.d := by
    have ht := hm' s i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
    · cases s <;> simp [Gap.atLine,hx,hy]
    all_goals simp only [missing,Gap.atLine]; omega
  have hgap (s : Bool) :
      gap (missing μ p.d side) (missing μ p.d (!side)) s = missing μ p.d (dir side s) := by
    cases s <;> rfl
  refine ⟨?_,vertical_flip (vertical hf hd hd2 hm hs) hs side,?_,?_,?_⟩
  · intro t ht
    rw [flip_row μ side t ht]
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact e0
    · exact e1
    · exact e2
    · exact hs 3 (by decide)
    · exact hs 4 (by decide)
    · exact e5
    · exact hs 6 (by decide)
    · exact hs 7 (by decide)
  · intro s
    rw [hgap]
    exact axis_flip side s (axis hf hd h3 hm (dir side s) _ (ha _))
  · cases side <;> simp [flip,coord,endpointCost] at hcap ⊢ <;> omega
  · intro hw' s t i ht hi h7 hg
    rw [hgap] at hg
    have hcap' : μ (7,0) + μ (7,7) ≤ 2 := by
      unfold endpointCost at hcap
      cases side <;> simp only [Bool.not_false,Bool.not_true] at hw' <;> omega
    have hai := ha (dir side s) i (by omega)
    rw [hg,add_zero] at hai
    rw [flip_entry μ side s (by decide : 0 ≤ 7),
      flip_entry μ side s (show i ≤ t by simp at ht; omega)]
    exact crossing_lower hf hd hd2 hm hs (hc.trans h0) hcap' (dir side s) t i ht hi h7
      (by cases dir side s <;> assumption) hai

theorem ordered (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = p.d) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ q : GridPt, ∀ e : Exp2, e 0 + e 1 < μ q → (shiftAt (center q) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) p.d)
    (h0 : p.c ≤ sectionOrder μ 0) (h1 : p.b ≤ sectionOrder μ 1)
    (h2 : p.e ≤ sectionOrder μ 2) (h5 : p.a ≤ sectionOrder μ 5)
    (h3 : 3 ≤ p.d) (hc : 3 ≤ p.c) (hw : p.w ≤ 28) :
    ∃ (ν : GridPt → ℕ) (u v : Gap), u.code ≤ v.code ∧ Data ν p u v := by
  have f := data_of (p:=p) hij hj hn hf hd hz hm hs h0 h1 h2 h5 h3 hc hw
  rcases le_total (missing μ p.d false).code (missing μ p.d true).code with h|h
  · exact ⟨_,_,_,h,f false⟩
  · exact ⟨_,_,_,h,f true⟩

theorem possibilities (u v : Gap) (ho : u.code ≤ v.code) (hc : u.cost + v.cost ≤ 28) :
    (u = ⟨0,0,0⟩ ∧ (v = ⟨0,0,0⟩ ∨ v = ⟨0,0,1⟩ ∨ v = ⟨0,0,2⟩ ∨ v = ⟨0,0,3⟩ ∨
      v = ⟨0,1,0⟩ ∨ v = ⟨0,1,1⟩ ∨ v = ⟨1,0,0⟩)) ∨
    (u = ⟨0,0,1⟩ ∧ (v = ⟨0,0,1⟩ ∨ v = ⟨0,0,2⟩ ∨ v = ⟨0,1,0⟩)) := by
  rcases u with ⟨a,b,c⟩
  rcases v with ⟨x,y,z⟩
  simp only [Gap.code,Gap.cost,Gap.mk.injEq] at ho hc ⊢
  by_cases hx : x = 0
  · by_cases hy : y = 0 <;> omega
  · omega

end Erdos699.Peaks.Eight.Quint.Geo.CutGrid
