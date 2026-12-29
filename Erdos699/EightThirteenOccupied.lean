module

public import Erdos699.EightThirteenPeaks
public import Erdos699.EightThirteenMass
public import Erdos699.EightThirteenSplit
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A heavy singleton or three occupied marks with sufficient total weight -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyThree
open Finset Slots Nine Solo ShortSpan Residual

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

variable {n j t : ℕ}

theorem partO (ht : t ∈ occupied) : rowPoints n j t ⊆ occupiedPoints n j :=
  fun _ hp => mem_biUnion.mpr ⟨t,ht,hp⟩

private theorem single_max {k : ℕ} (ht : t ∈ occupied) (hc : (rowPoints n j t).card = 1)
    (h : ∀ p ∈ occupiedPoints n j, score n j p < k) :
    massOf (score n j) (rowPoints n j t) < k := by
  obtain ⟨p,hp⟩ := card_eq_one.mp hc
  have ht' := partO (n:=n) (j:=j) ht
  rw [hp] at ht' ⊢
  rw [massOf,sum_singleton]
  exact h p (ht' (mem_singleton_self _))

private theorem o_card (n j : ℕ) : (occupiedPoints n j).card =
    (rowPoints n j 0).card + (rowPoints n j 1).card + (rowPoints n j 2).card +
      (rowPoints n j 5).card := by
  have h := occupiedPoints_sum (fun _ => 1) n j
  simpa [rowPoints_card,add_assoc] using h

private theorem o_total (n j : ℕ) (w : GridPt → ℕ) :
    massOf w (occupiedPoints n j) = massOf w (rowPoints n j 0) + massOf w (rowPoints n j 1) +
      massOf w (rowPoints n j 2) + massOf w (rowPoints n j 5) := by
  simp only [massOf,occupiedPoints_sum,rowPoints_sum]
  simp [add_assoc]

private theorem two_low {x : Quad} (h : PeakData x)
    (h0 : 789997 < x.c) (h1 : 787000 < x.b ∨ 785000 < x.d ∨ 779000 < x.a) : False := by
  rcases h1 with h1|h1|h1
  · have := h.b;omega
  · have := h.c;omega
  · have := h.a;omega

private theorem three_025 {x : Quad} (h : PeakData x) {u v w : ℕ}
    (hu : 1000000 ≤ x.c + 3 + 1997*0 + u)
    (hv : 1000000 ≤ x.d + 3 + 1997*2 + v)
    (hw : 1000000 ≤ x.a + 3 + 1997*5 + w)
    (lu : u < 291000) (lv : v < 291000) : 770000 ≤ u+v+w := by
  have hc := h.c
  have hf := h.f
  have hg := h.g
  omega

private theorem three_015 {x : Quad} (h : PeakData x) {u v w : ℕ}
    (hu : 1000000 ≤ x.c + 3 + 1997*0 + u)
    (hv : 1000000 ≤ x.b + 3 + 1997*1 + v)
    (hw : 1000000 ≤ x.a + 3 + 1997*5 + w)
    (lu : u < 291000) (lv : v < 291000) : 770000 ≤ u+v+w := by
  have hb := h.b
  have hd := h.d
  have he := h.e
  omega

private theorem three_012 {x : Quad} (h : PeakData x) {u v w : ℕ}
    (hu : 1000000 ≤ x.c + 3 + 1997*0 + u)
    (hv : 1000000 ≤ x.b + 3 + 1997*1 + v)
    (hw : 1000000 ≤ x.d + 3 + 1997*2 + w)
    (lu : u < 291000) (lv : v < 291000) : 770000 ≤ u+v+w := by
  have hb := h.b
  have hc := h.c
  have he := h.e
  omega

variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

private theorem pos (ht : t < 8) : 1 ≤ (rowPoints n j t).card := by
  rw [rowPoints_card]
  exact strong_one hij hj hbad (Or.inr (Or.inl hr)) ht

private theorem zero_card : (rowPoints n j 0).card = 1 :=
  le_antisymm (rowPoints_le hij hj hbad (by decide)) (pos hij hj hbad hr (by decide))

theorem heavy_six (ho : (occupiedPoints n j).card = 6) :
    ∃ p ∈ occupiedPoints n j, 210000 ≤ score n j p := by
  by_contra! h
  have hs := (slot_pack hij hj hbad).trans hr
  have hp := peak_data hij hj hbad hr
  have sl := fun {p t : ℕ} => singleton_level (p:=p) (t:=t) hij hj hbad hr
  have h0 := zero_card hij hj hbad hr
  have ha := sl (t:=0) (p:=5) (by decide) (congrArg Quad.c hs) h0
  have hb := single_max (by decide : 0 ∈ occupied) h0 h
  have h1 := pos hij hj hbad hr (by decide : 1 < 8)
  have h2 := pos hij hj hbad hr (by decide : 2 < 8)
  have h5 := pos hij hj hbad hr (by decide : 5 < 8)
  rw [o_card] at ho
  have hcases : (rowPoints n j 1).card = 1 ∨ (rowPoints n j 2).card = 1 ∨
      (rowPoints n j 5).card = 1 := by clear * - h0 h1 h2 h5 ho;omega
  apply two_low hp
  · change 789997 < low 9 1000000 n 5
    unfold massOf at hb
    clear * - ha hb
    generalize (∑ q ∈ rowPoints n j 0, score n j q) = v at ha hb
    omega
  rcases hcases with hc|hc|hc
  · left
    change 787000 < low 9 1000000 n 3
    have he := sl (t:=1) (p:=3) (by decide) (congrArg Quad.b hs) hc
    have hl := single_max (by decide : 1 ∈ occupied) hc h
    unfold massOf at hl
    clear * - he hl
    generalize (∑ q ∈ rowPoints n j 1, score n j q) = v at he hl
    omega
  · right;left
    change 785000 < low 9 1000000 n 7
    have he := sl (t:=2) (p:=7) (by decide) (congrArg Quad.d hs) hc
    have hl := single_max (by decide : 2 ∈ occupied) hc h
    unfold massOf at hl
    clear * - he hl
    generalize (∑ q ∈ rowPoints n j 2, score n j q) = v at he hl
    omega
  · right;right
    change 779000 < low 9 1000000 n 2
    have he := sl (t:=5) (p:=2) (by decide) (congrArg Quad.a hs) hc
    have hl := single_max (by decide : 5 ∈ occupied) hc h
    unfold massOf at hl
    clear * - he hl
    generalize (∑ q ∈ rowPoints n j 5, score n j q) = v at he hl
    omega

theorem three_of_five (ho : (occupiedPoints n j).card = 5)
    (h : ∀ p ∈ occupiedPoints n j, score n j p < 291000) :
    ∃ V ⊆ occupiedPoints n j, V.card = 3 ∧ 770000 ≤ massOf (score n j) V := by
  have hs := (slot_pack hij hj hbad).trans hr
  have hp := peak_data hij hj hbad hr
  have sl := fun {p t : ℕ} => singleton_level (p:=p) (t:=t) hij hj hbad hr
  have h0 := zero_card hij hj hbad hr
  have ha := sl (t:=0) (p:=5) (by decide) (congrArg Quad.c hs) h0
  have hb := single_max (by decide : 0 ∈ occupied) h0 h
  have h1 := pos hij hj hbad hr (by decide : 1 < 8)
  have h2 := pos hij hj hbad hr (by decide : 2 < 8)
  have h5 := pos hij hj hbad hr (by decide : 5 < 8)
  have hsum := o_total n j (score n j)
  have hcase : ∃ t ∈ occupied, (rowPoints n j t).card = 2 ∧
      770000 + massOf (score n j) (rowPoints n j t) ≤ massOf (score n j) (occupiedPoints n j) := by
    rw [o_card] at ho
    by_cases hc : (rowPoints n j 1).card = 1
    · have hl := single_max (by decide : 1 ∈ occupied) hc h
      have he := sl (t:=1) (p:=3) (by decide) (congrArg Quad.b hs) hc
      by_cases hd : (rowPoints n j 2).card = 1
      · have hu := sl (t:=2) (p:=7) (by decide) (congrArg Quad.d hs) hd
        have hv := three_012 hp ha he hu hb hl
        refine ⟨5,by decide,by clear * - h0 hc hd ho;omega,?_⟩
        rw [hsum]
        refine (Nat.add_le_add_right hv _).trans_eq ?_
        unfold massOf
        generalize (∑ q ∈ rowPoints n j 0, score n j q) = m0
        generalize (∑ q ∈ rowPoints n j 1, score n j q) = m1
        generalize (∑ q ∈ rowPoints n j 2, score n j q) = m2
        generalize (∑ q ∈ rowPoints n j 5, score n j q) = m5
        omega
      have hf : (rowPoints n j 5).card = 1 := by clear * - h0 hc hd ho h2 h5;omega
      have hu := sl (t:=5) (p:=2) (by decide) (congrArg Quad.a hs) hf
      have hv := three_015 hp ha he hu hb hl
      refine ⟨2,by decide,by clear * - h0 hc hf ho;omega,?_⟩
      rw [hsum]
      refine (Nat.add_le_add_right hv _).trans_eq ?_
      unfold massOf
      generalize (∑ q ∈ rowPoints n j 0, score n j q) = m0
      generalize (∑ q ∈ rowPoints n j 1, score n j q) = m1
      generalize (∑ q ∈ rowPoints n j 2, score n j q) = m2
      generalize (∑ q ∈ rowPoints n j 5, score n j q) = m5
      omega
    have hd : (rowPoints n j 2).card = 1 := by clear * - h0 hc h1 ho h2 h5;omega
    have hf : (rowPoints n j 5).card = 1 := by clear * - h0 hc h1 ho h2 h5;omega
    have hl := single_max (by decide : 2 ∈ occupied) hd h
    have he := sl (t:=2) (p:=7) (by decide) (congrArg Quad.d hs) hd
    have hu := sl (t:=5) (p:=2) (by decide) (congrArg Quad.a hs) hf
    have hv := three_025 hp ha he hu hb hl
    refine ⟨1,by decide,by clear * - h0 hd hf ho;omega,?_⟩
    rw [hsum]
    refine (Nat.add_le_add_right hv _).trans_eq ?_
    unfold massOf
    generalize (∑ q ∈ rowPoints n j 0, score n j q) = m0
    generalize (∑ q ∈ rowPoints n j 1, score n j q) = m1
    generalize (∑ q ∈ rowPoints n j 2, score n j q) = m2
    generalize (∑ q ∈ rowPoints n j 5, score n j q) = m5
    omega
  obtain ⟨t,ht,hc,hw⟩ := hcase
  have hsub : rowPoints n j t ⊆ occupiedPoints n j := partO ht
  refine ⟨_,sdiff_subset (t:=rowPoints n j t),by rw [card_sdiff_of_subset hsub,ho,hc],?_⟩
  have := sum_sdiff (f:=score n j) hsub
  clear * - hw this
  unfold massOf at *
  omega

end Erdos699.Peaks.Eight.Quint.TwentyThree
