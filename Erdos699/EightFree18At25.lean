module

public import Erdos699.EightThreeEach
public import Erdos699.EightRaisedCap25
public import Erdos699.EightPeakFree18
import all Erdos699.EightThirteenRoot
import all Erdos699.EightThirteenOccupied
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Support restrictions for eighteen free marks out of twenty-five

Degree 21 permits 249 conditions. A triple in the free rows receives
order six and the remaining free marks order four. The 36 conditions
left over give two different estimates on the occupied rows. Once the
free rows have size at least four, two rows of size four supply eight
marks on which the six heaviest can be raised.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}

theorem occ_pick (a b c d : ℕ) :
    Pick (score n j) (occupiedPoints n j)
      ((rowPoints n j 0).card * (c * (c + 1) / 2) +
       (rowPoints n j 1).card * (b * (b + 1) / 2) +
       (rowPoints n j 2).card * (d * (d + 1) / 2) +
       (rowPoints n j 5).card * (a * (a + 1) / 2))
      (c * axisRow n j 0 + b * axisRow n j 1 + d * axisRow n j 2 + a * axisRow n j 5) := by
  have h : rowPoints n j 0 ∪ rowPoints n j 1 ∪ rowPoints n j 2 ∪ rowPoints n j 5 =
      occupiedPoints n j := by
    ext p
    simp only [mem_union,mem_occupiedPoints,mem_rowPoints,mem_insert,mem_singleton]
    constructor
    · rintro (((⟨h,hs⟩|⟨h,hs⟩)|⟨h,hs⟩)|⟨h,hs⟩) <;> rw [h] <;> exact ⟨by omega,hs⟩
    · rintro ⟨h,hs⟩
      rcases h with h|h|h|h <;> rw [h] at hs ⊢ <;> simp [hs]
  rw [← h]
  exact (((Pick.flat _ c rfl).join (Pick.flat _ b rfl) (row_disjoint (by decide))).join
    (Pick.flat _ d rfl) (disjoint_union_left.mpr
      ⟨row_disjoint (by decide),row_disjoint (by decide)⟩)).join
    (Pick.flat _ a rfl) (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨row_disjoint (by decide),row_disjoint (by decide)⟩,row_disjoint (by decide)⟩)

variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (ht : strongCount n j = 25)
include hij hj hbad hr ht

theorem raised_split {k a b z u : ℕ} (hk : 21 ≤ k) (hu : k ≤ 35)
    (h : Pick (score n j) (freeSet n j) a z)
    (g : Pick (score n j) (occupiedPoints n j) b u)
    (hb : a+b ≤ 20*k-171) : z+u ≤ 1000000*k+136 := by
  have t := h.join g (free_rows_split n j)
  rw [free_rows_union] at t
  obtain ⟨m,hm,hs⟩ := t
  exact hs.trans (Geo.High.raised_cap25 hij hj hbad hr ht.le hk hu m (hm.trans hb))

variable (hf : (freeSet n j).card = 18)
include hf

omit hij hj hbad hr in
theorem seven_occupied : (occupiedPoints n j).card = 7 := by
  have hu : (freeSet n j).card + (occupiedPoints n j).card = 25 := by
    rw [← card_union_of_disjoint (free_rows_split n j),free_rows_union,points_card,ht]
  omega

private theorem small_occ_pick :
    ∃ z, Pick (score n j) (occupiedPoints n j) 36 z ∧ 3068316 < z := by
  have ho := seven_occupied ht hf
  have h0 : (rowPoints n j 0).card = 1 := by
    apply Nat.le_antisymm (rowPoints_le hij hj hbad (by decide))
    rw [rowPoints_card]
    exact strong_one hij hj hbad (Or.inr (Or.inl hr)) (by decide)
  obtain ⟨y0,y1,y2,_,_,y5,_,_⟩ := row_prices hij hj hbad hr
  have hm : 3989960 ≤ massOf (score n j) (occupiedPoints n j) +
      low 9 1000000 n 2 + low 9 1000000 n 3 + low 9 1000000 n 5 + low 9 1000000 n 7 := by
    rw [o_total]
    rw [o_card] at ho
    clear * - ho y0 y1 y2 y5
    unfold axisRow at y0 y1 y2 y5
    omega
  have hp := (PeakBoundary.free18_5102 hij hj hbad hr).1
  simp only [Quad.sum,levels,Quad.pack] at hp
  rcases hp with hp|hp
  · obtain ⟨z,hz,hz'⟩ := Pick.raise (score n j) 2 5 ho (by decide)
    refine ⟨z,hz,?_⟩
    clear * - hm hp hz'
    omega
  have hs := partO (n:=n) (j:=j) (by decide : 0 ∈ occupied)
  have he : (occupiedPoints n j \ rowPoints n j 0).card = 6 := by
    rw [card_sdiff_of_subset hs,ho,h0]
  have hu : massOf (score n j) (occupiedPoints n j \ rowPoints n j 0) + axisRow n j 0 =
      massOf (score n j) (occupiedPoints n j) := sum_sdiff hs
  obtain ⟨z,hz,hz'⟩ := Pick.raise (score n j) 2 1 he (by decide)
  refine ⟨_,(Pick.flat (score n j) 5 h0).fill hz hs,?_⟩
  clear * - hm hp h0 y0 hu hz'
  unfold axisRow at y0 hu
  omega

theorem free18_triple {A : Finset GridPt} (ha : A ⊆ freeSet n j) (he : A.card = 3) :
    massOf (score n j) A < 989990 := by
  obtain ⟨z,hz,hz'⟩ := small_occ_pick hij hj hbad hr ht hf
  have hc : (freeSet n j \ A).card = 15 := by rw [card_sdiff_of_subset ha,hf,he]
  have hu : massOf (score n j) (freeSet n j \ A) + massOf (score n j) A =
      massOf (score n j) (freeSet n j) := sum_sdiff ha
  have hp := (Pick.flat (score n j) 6 he).fill (Pick.flat (score n j) 4 hc) ha
  have hb := raised_split hij hj hbad hr ht (k:=21) le_rfl (by decide) hp hz (by decide)
  have hl := free_low hij hj hbad (Or.inr (Or.inl hr))
  change 4000000 ≤ massOf (score n j) (freeSet n j) + 2000*(24-(freeSet n j).card) + 40 at hl
  clear * - hb hl hf hu hz'
  omega

theorem free18_four {t : ℕ} (hp : t ∈ frees) : 4 ≤ (rowPoints n j t).card := by
  by_contra! h
  have he : (rowPoints n j t).card = 3 :=
    Nat.le_antisymm (Nat.le_of_lt_succ h) (three_each hij hj hbad hr hp)
  have hu := free18_triple hij hj hbad hr ht hf (part hp) he
  have hl := row_low hij hj hbad (Or.inr (Or.inl hr)) hp
  change 999990 ≤ massOf (score n j) (rowPoints n j t) + 2000*(t+1-(rowPoints n j t).card) at hl
  simp [frees] at hp
  omega

theorem free18_pick :
    ∃ z, Pick (score n j) (freeSet n j) 210 z ∧ 17445825 ≤ z := by
  have hl (t : ℕ) (h : t ∈ frees) := free18_four hij hj hbad hr ht hf h
  have h3 := Nat.le_antisymm (rowPoints_le hij hj hbad (by decide : 3 < 8)) (hl 3 (by decide))
  obtain ⟨t,h,hn,he⟩ := other_four hf h3 hl
  let A := rowPoints n j t ∪ rowPoints n j 3
  have hd : Disjoint (rowPoints n j t) (rowPoints n j 3) := row_disjoint hn
  have hs : A ⊆ freeSet n j := union_subset (part h) (part (by decide))
  have ha : A.card = 8 := by unfold A; rw [card_union_of_disjoint hd,he,h3]
  have hc : (freeSet n j \ A).card = 10 := by rw [card_sdiff_of_subset hs,hf,ha]
  have hm : 1991980 ≤ massOf (score n j) A := by
    have lo := row_low hij hj hbad (Or.inr (Or.inl hr)) h
    have lo3 := row_low hij hj hbad (Or.inr (Or.inl hr)) (by decide : 3 ∈ frees)
    change 999990 ≤ massOf (score n j) (rowPoints n j t) + 2000*(t+1-(rowPoints n j t).card) at lo
    change 999990 ≤ massOf (score n j) (rowPoints n j 3) + 2000*(4-(rowPoints n j 3).card) at lo3
    have heq : massOf (score n j) A = axisRow n j t + axisRow n j 3 := sum_union hd
    simp [frees] at h
    clear * - heq h he h3 lo lo3
    unfold axisRow at heq
    omega
  have hu : massOf (score n j) (freeSet n j \ A) + massOf (score n j) A =
      massOf (score n j) (freeSet n j) := sum_sdiff hs
  obtain ⟨z,hz,hz'⟩ := Pick.raise (score n j) 4 6 ha (by decide)
  refine ⟨_,hz.fill (Pick.flat (score n j) 4 hc) hs,?_⟩
  have low := free_low hij hj hbad (Or.inr (Or.inl hr))
  change 4000000 ≤ massOf (score n j) (freeSet n j) + 2000*(24-(freeSet n j).card) + 40 at low
  clear * - hz' low hm hu hf
  omega

theorem free18_shape :
    (rowPoints n j 0).card = 1 ∧ (rowPoints n j 1).card = 2 ∧
    2 ≤ (rowPoints n j 2).card ∧ (rowPoints n j 2).card + (rowPoints n j 5).card = 4 ∧
    ∀ t ∈ frees, 4 ≤ (rowPoints n j t).card := by
  have ho := seven_occupied ht hf
  rw [o_card] at ho
  have lo (t : ℕ) (h : t < 8) : 1 ≤ (rowPoints n j t).card := by
    rw [rowPoints_card]
    exact strong_one hij hj hbad (Or.inr (Or.inl hr)) h
  have h0 := Nat.le_antisymm (rowPoints_le hij hj hbad (by decide : 0 < 8)) (lo 0 (by decide))
  have u1 := rowPoints_le hij hj hbad (by decide : 1 < 8)
  have u2 := rowPoints_le hij hj hbad (by decide : 2 < 8)
  have l1 := lo 1 (by decide)
  have l2 := lo 2 (by decide)
  obtain ⟨z,hz,hz'⟩ := free18_pick hij hj hbad hr ht hf
  have cap {b v : ℕ} (q : Pick (score n j) (occupiedPoints n j) b v) (hb : b ≤ 39) :
      v ≤ 3554311 := by
    have hh := raised_split hij hj hbad hr ht (k:=21) le_rfl (by decide) hz q (by omega)
    clear * - hh hz'
    omega
  obtain ⟨y0,y1,y2,_,_,y5,_,_⟩ := row_prices hij hj hbad hr
  obtain ⟨_,p1,p2,p3⟩ := PeakBoundary.free18_5102 hij hj hbad hr
  simp only [levels,Quad.pack] at p1 p2 p3
  have h1 : (rowPoints n j 1).card = 2 := by
    by_contra! hn
    by_cases h : (rowPoints n j 2).card ≤ 2
    · have hv := cap (occ_pick 1 5 5 2) (by clear * - ho h0 l1 u1 hn h; omega)
      clear * - hv h h0 u1 l1 hn ho p1 y0 y1 y2 y5
      omega
    have hv := cap (occ_pick 2 5 5 1) (by clear * - ho h0 l1 u1 hn h u2; omega)
    clear * - hv h h0 u1 u2 l1 hn ho p2 y0 y1 y2 y5
    omega
  have h2 : 2 ≤ (rowPoints n j 2).card := by
    by_contra! hn
    have hv := cap (occ_pick 1 2 5 5) (by clear * - ho h0 h1 l2 hn; omega)
    clear * - hv h0 h1 l2 hn ho p3 y0 y1 y2 y5
    omega
  exact ⟨h0,h1,h2,by omega,fun _ h => free18_four hij hj hbad hr ht hf h⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive
