module

public import Erdos699.EightClippedPlans
public import Erdos699.EightClippedPeaks
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A singleton on row two with five active positions on rows four, six and seven

For an endpoint of row two, subtract three orders from the axis through
that endpoint. For the middle point, subtract one order from each of the
first two lines of both families. In either case the worst cost on each
row can be checked independently of the positions on all the other rows.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
open Finset Nine Solo ShortSpan
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

namespace Singleton

private def size (t : ℕ) := ([1,2,1,4,5,2,5,5] : List ℕ).getD t 0

private def edgeL : Plan := ⟨[11,6,10,8,6,2,5,5],[3],[]⟩
private def edgeR : Plan := ⟨[11,6,10,8,6,2,5,5],[],[3]⟩
private def middle : Plan := ⟨[10,6,9,8,6,4,6,5],[1,1],[1,1]⟩
private def edgeCost : List ℕ := [36,27,28,123,90,6,75,75]
private def midCost : List ℕ := [36,20,28,112,81,20,93,70]

private def test (w : Plan) (i : ℕ) (b : List ℕ) : Prop :=
  ∀ t ∈ range 8, ∀ V ∈ (range (t+1)).powersetCard (size t),
    (t = 2 → V = {i}) →
      (∑ s ∈ V, w.order (t,s) * (w.order (t,s) + 1) / 2) ≤ b.getD t 0

private theorem checkedL : test edgeL 0 edgeCost := by unfold test; decide +kernel
private theorem checkedR : test edgeR 2 edgeCost := by unfold test; decide +kernel
private theorem checkedM : test middle 1 midCost := by unfold test; decide +kernel

private theorem reject {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hc : strongCount n j ≤ 25)
    (hs : ∀ t < 8, (strongMarks n j t).card = size t)
    {w : Plan} {i L : ℕ} {b : List ℕ}
    (hi : strongMarks n j 2 = {i})
    (hv : test w i b)
    (hb : (∑ t ∈ range 8, b.getD t 0) ≤ 460)
    (hl : (∑ t ∈ range 8, (t+1-size t)*w.r t) ≤ L)
    (hx : w.r 5*(levels n).a + w.r 1*(levels n).b +
      w.r 0*(levels n).c + w.r 2*(levels n).d < w.target29 1 L) : False := by
  apply hx.not_ge
  apply single29 hij hj hbad hr hc
  · rw [plan_points_sum]
    refine le_trans (sum_le_sum ?_) hb
    intro t ht
    have ht' := mem_range.mp ht
    refine hv t ht _ (mem_powersetCard.mpr
      ⟨strong_sub_grid hij hj hbad ht',hs t ht'⟩) ?_
    rintro rfl
    exact hi
  · refine le_trans (sum_le_sum ?_) hl
    intro t ht
    have ht' := mem_range.mp ht
    refine le_trans (sum_le_sum (fun s _ => Nat.sub_le (w.r t) (w.a s+w.b (t-s)))) ?_
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset (strong_sub_grid hij hj hbad ht'),
      card_range,hs t ht']

end Singleton

theorem no_12145255 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hc : strongCount n j ≤ 25)
    (hs : ∀ t < 8, (strongMarks n j t).card = ([1,2,1,4,5,2,5,5] : List ℕ).getD t 0) :
    False := by
  obtain ⟨hp,hq⟩ := PeakBoundary.singleton_peaks hij hj hbad hr
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show (strongMarks n j 2).card = 1 from hs 2 (by decide))
  have hu : i ∈ range (2+1) :=
    strong_sub_grid hij hj hbad (by decide : 2 < 8) (by rw [hi]; exact mem_singleton_self _)
  rw [mem_range] at hu
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact Singleton.reject hij hj hbad hr hc hs (L:=53) hi Singleton.checkedL
      (by decide +kernel) (by decide +kernel) hp
  · exact Singleton.reject hij hj hbad hr hc hs (L:=61) hi Singleton.checkedM
      (by decide +kernel) (by decide +kernel) hq
  · exact Singleton.reject hij hj hbad hr hc hs (L:=53) hi Singleton.checkedR
      (by decide +kernel) (by decide +kernel) hp

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
