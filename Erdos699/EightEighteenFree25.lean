module

public import Erdos699.EightSeventeenFree
public import Erdos699.EightFreeGenus25
public import Erdos699.EightPeakSeventeen5102
import all Erdos699.EightThirteenRoot
import all Erdos699.EightThirteenOccupied
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Two choices of interpolation orders for seventeen free marks out of twenty-five. -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

private theorem heavy12 (hc : (freeSet n j).card = 17) :
    ∃ z, Pick (score n j) (freeSet n j) 175 z ∧ 16192669 ≤ z := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  obtain ⟨t,ht,h5⟩ := long_row hc
  obtain ⟨A,ha,he⟩ := exists_subset_card_eq h5
  have hs := ha.trans (part ht)
  have hm : massOf (score n j) A ≤ 1000001 :=
    (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => Nat.zero_le _)).trans
      (row_high hij hj hbad hp (by simp [frees] at ht; omega))
  have hf := free_low hij hj hbad hp
  change 4000000 ≤ massOf (score n j) (freeSet n j) + 2000*(24-(freeSet n j).card) + 40 at hf
  have hQ : (freeSet n j \ A).card = 12 := by rw [card_sdiff_of_subset hs,hc,he]
  have ht' : massOf (score n j) (freeSet n j \ A) + massOf (score n j) A =
      massOf (score n j) (freeSet n j) := sum_sdiff hs
  obtain ⟨z,hz,hz'⟩ := Pick.raise (score n j) 4 1 hQ (by decide)
  refine ⟨_,(Pick.flat (score n j) 4 he).fill hz hs,?_⟩
  clear * - hf hm ht' hc hz'
  omega

private theorem price_case (ho : (occupiedPoints n j).card = 8) :
    let A := massOf (score n j) (rowPoints n j 0)
    let B := massOf (score n j) (rowPoints n j 1)
    let S := massOf (score n j) (occupiedPoints n j)
    2807343 < 2*S + A + B ∨ 3056172 < 2*S + 2*A + B := by
  have hs := slot_pack hij hj hbad
  rw [hr] at hs
  have h0 := occupied_mass hij hj hbad hr (p:=5) (t:=0) (by decide) (congrArg Quad.c hs)
  have h1 := occupied_mass hij hj hbad hr (p:=3) (t:=1) (by decide) (congrArg Quad.b hs)
  have h2 := occupied_mass hij hj hbad hr (p:=7) (t:=2) (by decide) (congrArg Quad.d hs)
  have h5 := occupied_mass hij hj hbad hr (p:=2) (t:=5) (by decide) (congrArg Quad.a hs)
  have u0 := rowPoints_le hij hj hbad (by decide : 0 < 8)
  have u1 := rowPoints_le hij hj hbad (by decide : 1 < 8)
  have u2 := rowPoints_le hij hj hbad (by decide : 2 < 8)
  have u5 := rowPoints_le hij hj hbad (by decide : 5 < 8)
  have l0 : 1 ≤ (rowPoints n j 0).card := by
    rw [rowPoints_card];exact strong_one hij hj hbad (Or.inr (Or.inl hr)) (by decide)
  have l1 : 1 ≤ (rowPoints n j 1).card := by
    rw [rowPoints_card];exact strong_one hij hj hbad (Or.inr (Or.inl hr)) (by decide)
  have h := PeakBoundary.seventeen5102 hij hj hbad hr
  simp only [Quad.sum,levels,Quad.pack] at h
  dsimp only
  rw [o_card] at ho
  rw [o_total]
  clear * - h0 h1 h2 h5 u0 u1 u2 u5 l0 l1 h ho
  omega

omit hr in
theorem occupied_pick19 (ho : (occupiedPoints n j).card = 8) {b : ℕ} (hb : b = 3 ∨ b = 4) :
    ∃ c z, Pick (score n j) (occupiedPoints n j) c z ∧
      c ≤ (if b = 3 then 33 else 37) ∧
      2*massOf (score n j) (occupiedPoints n j) +
      (b-2)*massOf (score n j) (rowPoints n j 0) +
      massOf (score n j) (rowPoints n j 1) ≤ z := by
  have hc0 := rowPoints_le hij hj hbad (by decide : 0 < 8)
  have hc1 := rowPoints_le hij hj hbad (by decide : 1 < 8)
  have hd : Disjoint (rowPoints n j 0) (rowPoints n j 1) := row_disjoint (by decide)
  let A := rowPoints n j 0 ∪ rowPoints n j 1
  have hs : A ⊆ occupiedPoints n j := union_subset (partO (by decide)) (partO (by decide))
  have he : A.card = (rowPoints n j 0).card + (rowPoints n j 1).card :=
    card_union_of_disjoint hd
  have hR := card_sdiff_of_subset hs
  have hU : massOf (score n j) A =
      massOf (score n j) (rowPoints n j 0) + massOf (score n j) (rowPoints n j 1) :=
    sum_union hd
  have hS : massOf (score n j) (occupiedPoints n j \ A) + massOf (score n j) A =
      massOf (score n j) (occupiedPoints n j) := sum_sdiff hs
  have hp := (Pick.flat (score n j) b (rfl : (rowPoints n j 0).card = _)).join
    (Pick.flat (score n j) 3 (rfl : (rowPoints n j 1).card = _)) hd
  have ht := hp.fill (Pick.flat (score n j) 2 (rfl : (occupiedPoints n j \ A).card = _)) hs
  refine ⟨_,_,ht,?_⟩
  clear * - hR ho hc0 hc1 he hS hU hb
  subst A
  rcases hb with rfl | rfl <;> norm_num <;> omega

theorem eighteen_free_at_25 (ht : strongCount n j = 25) : 18 ≤ (freeSet n j).card := by
  by_contra! hl
  have hc : (freeSet n j).card = 17 := by have := seventeen_free hij hj hbad hr; omega
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have hn := Geo.High.no_root_at_17 hij hj hbad hr ht hc.le
  have ho : (occupiedPoints n j).card = 8 := by
    have hu : (freeSet n j).card + (occupiedPoints n j).card = 25 := by
      rw [← card_union_of_disjoint (free_rows_split n j),free_rows_union,points_card,ht]
    omega
  have cap {a b z v : ℕ} (p : Pick (score n j) (freeSet n j) a z)
      (q : Pick (score n j) (occupiedPoints n j) b v) (h : a+b ≤ 208) : z+v ≤ 19000012 := by
    have hx := p.join q (free_rows_split n j)
    rw [free_rows_union] at hx
    obtain ⟨m,hm,hs⟩ := hx
    exact hs.trans (equation_bound hij hj hbad hp hn (by decide : 19 ≤ 20) m (hm.trans h))
  rcases price_case hij hj hbad hr ho with h|h
  · obtain ⟨z,p,hz⟩ := heavy12 hij hj hbad hr hc
    obtain ⟨b,v,q,hb,hv⟩ := occupied_pick19 hij hj hbad ho (Or.inl rfl)
    change b ≤ 33 at hb
    have hx := cap p q (by omega)
    clear * - hx h hv hz
    omega
  · have hf := free_low hij hj hbad hp
    change 4000000 ≤ massOf (score n j) (freeSet n j) + 2000*(24-(freeSet n j).card) + 40 at hf
    obtain ⟨b,v,q,hb,hv⟩ := occupied_pick19 hij hj hbad ho (Or.inr rfl)
    change b ≤ 37 at hb
    have hx := cap (Pick.flat (score n j) 4 hc) q (by change 170+b ≤ 208; omega)
    clear * - hx h hv hf hc
    omega

end Erdos699.Peaks.Eight.Quint.TwentyFive
