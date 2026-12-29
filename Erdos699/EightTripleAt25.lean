module

public import Erdos699.EightFree18At25
public import Erdos699.EightPeakFreeTriples
public import Erdos699.EightEighteenFree25
import all Erdos699.EightThirteenOccupied
import all Erdos699.EightSixteenFree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Every free row has at least four marks at count twenty-five

With nineteen free marks use degree nineteen and order six at three
chosen marks. At larger free counts there is room in degree twenty-one
for order seven or six. The order on every other free mark is three.
-/


@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive
open Nine Nine.Combine Slots MvPolynomial Finset Solo ShortSpan Centered TwentyFour TwentyThree
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1000000000

theorem score19_at25 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hc : strongCount n j ≤ 25) {k : ℕ} (hk : k ≤ 19) (m : GridPt → ℕ)
    (ht : (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ TwentyFour.budget k) :
    (∑ p ∈ points n j, m p * TwentyThree.score n j p) ≤ 1000000*k+12 := by
  by_contra! h
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  suffices hr' : ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^3825) ∧
      eval ![(n:ℤ),(j:ℤ)] F = 0 by
    obtain ⟨F,hf,hd,hb,hz⟩ := hr'
    exact Geo.High.degree_nineteen_at25 hij hj hbad hr hc hf (hd.trans hk)
      (fun e => (hb e).trans (Nat.pow_le_pow_right (by decide) (by decide : 3825 ≤ 3840))) hz
  apply exact_root (PeakBoundary.triple_large hij hj hbad hp) hij.le (by omega)
    (hk.trans (by decide)) (point_bounds hij hj hbad) ht
  refine (Nat.pow_lt_pow_right (by omega : 1 < n) h).trans_le ?_
  rw [← prod_pow_eq_pow_sum,← prod_pow]
  refine prod_le_prod fun p hp => ?_
  have hpos : 0 < Nat.gcd (n-p.1) (j-p.2) :=
    Nat.gcd_pos_of_pos_left _ (by have := (mem_points.mp hp).1; omega)
  rw [← pow_mul, Nat.mul_comm (m p) 1000000, pow_mul _ 1000000, Nat.mul_comm (m p), pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self n (pow_pos hpos _).ne') _



private theorem price_contradiction {a b c d A B C D X Y Z W i j k P Q : ℕ}
    (y0 : 1000000 + 2000*1 ≤ C + Z + 2010)
    (y1 : 1000000 + 2000*i ≤ B + Y + 4010)
    (y2 : 1000000 + 2000*j ≤ D + W + 6010)
    (y5 : 1000000 + 2000*k ≤ A + X + 12010)
    (p : a*A + b*B + c*C + d*D < P)
    (h : c*Z + b*Y + d*W + a*X ≤ Q)
    (hd : P + Q + (12010*a + 4010*b + 2010*c + 6010*d) ≤
      a*(1000000+2000*k) + b*(1000000+2000*i) + c*(1000000+2000*1) + d*(1000000+2000*j)) :
    False := by
  linarith only [Nat.mul_le_mul_left c y0, Nat.mul_le_mul_left b y1,
    Nat.mul_le_mul_left d y2, Nat.mul_le_mul_left a y5, p,h,hd]

private theorem nine_cases {f x y z : ℕ} (hf : 19 ≤ f)
    (ht : f + (1+x+y+z) = 25) (hx : 1 ≤ x) (hu : x ≤ 2) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    (f = 19 ∧ x = 2 ∧
        y = 2 ∧ z = 1) ∨
      (f = 19 ∧ x = 1 ∧
        y = 3 ∧ z = 1) ∨
      (f = 19 ∧ x = 1 ∧
        y = 1 ∧ z = 3) ∨
      (f = 19 ∧ x = 1 ∧
        y = 2 ∧ z = 2) ∨
      (f = 19 ∧ x = 2 ∧
        y = 1 ∧ z = 2) ∨
      (f = 20 ∧ x = 2 ∧
        y = 1 ∧ z = 1) ∨
      (f = 20 ∧ x = 1 ∧
        y = 2 ∧ z = 1) ∨
      (f = 20 ∧ x = 1 ∧
        y = 1 ∧ z = 2) ∨
      (f = 21 ∧ x = 1 ∧
        y = 1 ∧ z = 1) := by
  have h1 : x = 1 ∨ x = 2 := by omega
  have h2 : y = 1 ∨ y = 2 ∨ y = 3 := by omega
  have h3 : z = 1 ∨ z = 2 ∨ z = 3 := by omega
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl|rfl <;> rcases h3 with rfl|rfl|rfl <;>
    simp <;> omega

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (ht : strongCount n j = 25)
include hij hj hbad hr ht

theorem split19_at25 {a b z u : ℕ} (h : Pick (score n j) (freeSet n j) a z)
    (g : Pick (score n j) (occupiedPoints n j) b u) (hb : a+b ≤ 208) : z+u ≤ 19000012 := by
  have t := h.join g (free_rows_split n j)
  rw [free_rows_union] at t
  obtain ⟨m,hm,hs⟩ := t
  exact hs.trans (score19_at25 hij hj hbad hr ht.le (k:=19) le_rfl m (hm.trans hb))

private theorem triple_reserve {A : Finset GridPt} (ha : A ⊆ freeSet n j) (he : A.card = 3)
    (hm : 989990 ≤ massOf (score n j) A) {b v : ℕ}
    (q : Pick (score n j) (occupiedPoints n j) b v) :
    ((freeSet n j).card = 19 → b ≤ 49 → v ≤ 4060162) ∧
    ((freeSet n j).card = 20 → b ≤ 63 → v ≤ 5064296) ∧
    ((freeSet n j).card = 21 → b ≤ 78 → v ≤ 6048286) := by
  have hu : massOf (score n j) (freeSet n j \ A) + massOf (score n j) A =
      massOf (score n j) (freeSet n j) := sum_sdiff ha
  have hl := free_low hij hj hbad (Or.inr (Or.inl hr))
  change 4000000 ≤ massOf (score n j) (freeSet n j) + 2000*(24-(freeSet n j).card) + 40 at hl
  refine ⟨?_,?_,?_⟩
  · intro hf hb
    have hc : (freeSet n j \ A).card = 16 := by rw [card_sdiff_of_subset ha,hf,he]
    have h := (Pick.flat (score n j) 6 he).fill (Pick.flat (score n j) 3 hc) ha
    have ht' := split19_at25 hij hj hbad hr ht h q ((Nat.add_le_add_left hb _).trans (by decide))
    clear * - ht' hl hf hu hm
    omega
  · intro hf hb
    have hc : (freeSet n j \ A).card = 17 := by rw [card_sdiff_of_subset ha,hf,he]
    have h := (Pick.flat (score n j) 7 he).fill (Pick.flat (score n j) 3 hc) ha
    have ht' := raised_split hij hj hbad hr ht (k:=21) le_rfl (by decide) h q ((Nat.add_le_add_left hb _).trans (by decide))
    clear * - ht' hl hf hu hm
    omega
  intro hf hb
  have hc : (freeSet n j \ A).card = 18 := by rw [card_sdiff_of_subset ha,hf,he]
  have h := (Pick.flat (score n j) 6 he).fill (Pick.flat (score n j) 3 hc) ha
  have ht' := raised_split hij hj hbad hr ht (k:=21) le_rfl (by decide) h q ((Nat.add_le_add_left hb _).trans (by decide))
  clear * - ht' hl hf hu hm
  omega

theorem free_triple_at_25 {A : Finset GridPt} (ha : A ⊆ freeSet n j) (he : A.card = 3) :
    massOf (score n j) A < 989990 := by
  by_contra! hm
  have hf := eighteen_free_at_25 hij hj hbad hr ht
  by_cases h18 : (freeSet n j).card = 18
  · exact hm.not_gt (free18_triple hij hj hbad hr ht h18 ha he)
  have htotal : (freeSet n j).card + (occupiedPoints n j).card = 25 := by
    rw [← card_union_of_disjoint (free_rows_split n j),free_rows_union,points_card,ht]
  rw [o_card] at htotal
  have lo (t : ℕ) (h : t < 8) : 1 ≤ (rowPoints n j t).card := by
    rw [rowPoints_card]
    exact strong_one hij hj hbad (Or.inr (Or.inl hr)) h
  have h0 := Nat.le_antisymm (rowPoints_le hij hj hbad (by decide : 0 < 8)) (lo 0 (by decide))
  have u1 := rowPoints_le hij hj hbad (by decide : 1 < 8)
  have l1 := lo 1 (by decide)
  have l2 := lo 2 (by decide)
  have l5 := lo 5 (by decide)
  obtain ⟨y0,y1,y2,_,_,y5,_,_⟩ := row_prices hij hj hbad hr
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9⟩ := PeakBoundary.free_triples_5102 hij hj hbad hr
  simp only [Quad.dot,levels,Quad.pack] at p1 p2 p3 p4 p5 p6 p7 p8 p9
  have cap := @triple_reserve n j hij hj hbad hr ht A ha he hm
  have ht' : (freeSet n j).card + (1 + (rowPoints n j 1).card +
      (rowPoints n j 2).card + (rowPoints n j 5).card) = 25 := by
    clear * - h0 htotal
    omega
  have cases := nine_cases (by clear * - hf h18; omega : 19 ≤ (freeSet n j).card) ht' l1 u1 l2 l5
  rw [h0] at y0
  rcases cases with ⟨e,a,b,c⟩|⟨e,a,b,c⟩|⟨e,a,b,c⟩|⟨e,a,b,c⟩|⟨e,a,b,c⟩|⟨e,a,b,c⟩|⟨e,a,b,c⟩|⟨e,a,b,c⟩|⟨e,a,b,c⟩
  · have h := (cap (occ_pick 4 3 5 3)).1 e (by rw [h0,a,b,c])
    apply price_contradiction y0 y1 y2 y5 p1 h
    rw [a,b,c]; decide
  · have h := (cap (occ_pick 4 6 5 1)).1 e (by rw [h0,a,b,c])
    apply price_contradiction y0 y1 y2 y5 p2 h
    rw [a,b,c]; decide
  · have h := (cap (occ_pick 1 6 5 4)).1 e (by rw [h0,a,b,c])
    apply price_contradiction y0 y1 y2 y5 p3 h
    rw [a,b,c]; decide
  · have h := (cap (occ_pick 2 6 5 2)).1 e (by rw [h0,a,b,c]; decide)
    apply price_contradiction y0 y1 y2 y5 p4 h
    rw [a,b,c]; decide
  · have h := (cap (occ_pick 2 3 5 5)).1 e (by rw [h0,a,b,c]; decide)
    apply price_contradiction y0 y1 y2 y5 p5 h
    rw [a,b,c]; decide
  · have h := (cap (occ_pick 5 3 5 6)).2.1 e (by rw [h0,a,b,c])
    apply price_contradiction y0 y1 y2 y5 p6 h
    rw [a,b,c]
  · have h := (cap (occ_pick 5 6 5 3)).2.1 e (by rw [h0,a,b,c])
    apply price_contradiction y0 y1 y2 y5 p7 h
    rw [a,b,c]
  · have h := (cap (occ_pick 2 6 6 5)).2.1 e (by rw [h0,a,b,c])
    apply price_contradiction y0 y1 y2 y5 p8 h
    rw [a,b,c]
  · have h := (cap (occ_pick 5 6 6 6)).2.2 e (by rw [h0,a,b,c])
    apply price_contradiction y0 y1 y2 y5 p9 h
    rw [a,b,c]

theorem four_each_at_25 {t : ℕ} (hp : t ∈ frees) : 4 ≤ (rowPoints n j t).card := by
  by_contra! h
  have he : (rowPoints n j t).card = 3 :=
    Nat.le_antisymm (Nat.le_of_lt_succ h) (three_each hij hj hbad hr hp)
  have hu := free_triple_at_25 hij hj hbad hr ht (part hp) he
  have hl := row_low hij hj hbad (Or.inr (Or.inl hr)) hp
  change 999990 ≤ massOf (score n j) (rowPoints n j t) + 2000*(t+1-(rowPoints n j t).card) at hl
  simp [frees] at hp
  omega

end Erdos699.Peaks.Eight.Quint.TwentyFive
