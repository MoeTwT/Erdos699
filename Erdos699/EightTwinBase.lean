module

public import Erdos699.EightClippedPlans
import Mathlib.Data.Finset.Powerset

/-!
# The two-position row and the singleton row

The four full rows are fixed. The remaining four sets determine the
conditions imposed by a plan and the orders omitted by that plan.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Twin
open Finset Slots Nine Solo ShortSpan TwentyThree Geo
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

def terms : List (Plan × ℕ) :=
  [(⟨[18,17,14,13,10,12,9,8],[7,5,2,0],[7,5,2,0]⟩,82),
   (⟨[18,13,12,14,11,11,9,8],[6,3,3,1],[6,4,3,2]⟩,62),
   (⟨[18,13,12,14,11,11,9,8],[6,4,3,2],[6,3,3,1]⟩,62),
   (⟨[13,11,10,10,8,9,7,6],[3,3,1,0],[3,3,1,0]⟩,59),
   (⟨[13,11,10,11,9,9,8,7],[3,3,2,1],[3,3,2,1]⟩,58),
   (⟨[15,11,10,12,10,11,8,7],[3,2,2,2],[5,4,3,0]⟩,62),
   (⟨[15,11,10,12,10,11,8,7],[5,4,3,0],[3,2,2,2]⟩,62),
   (⟨[10,8,8,10,8,11,7,7],[2,1,2,0],[1,3,2,2]⟩,79),
   (⟨[10,8,8,10,8,11,7,7],[1,3,2,2],[2,1,2,0]⟩,79),
   (⟨[12,9,11,11,9,14,8,8],[4,4,1,3],[1,2,4,0]⟩,95),
   (⟨[12,9,11,11,9,14,8,8],[1,2,4,0],[4,4,1,3]⟩,95),
   (⟨[10,6,8,9,7,11,7,7],[2,1,0,2],[0,2,3,0]⟩,88),
   (⟨[10,6,8,9,7,11,7,7],[0,2,3,0],[2,1,0,2]⟩,88),
   (⟨[11,7,6,9,7,10,6,6],[3,3,1,0],[1,0,0,0]⟩,70),
   (⟨[11,7,6,9,7,10,6,6],[1,0,0,0],[3,3,1,0]⟩,70)]

def rowCost (w : Plan) (t : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ s ∈ S, w.order (t,s) * (w.order (t,s) + 1) / 2

def rowFee (w : Plan) (t : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ s ∈ range (t+1) \ S, w.order (t,s)

def fixed (w : Plan) : ℕ :=
  rowCost w 0 (range 1) + rowCost w 1 (range 2) +
  rowCost w 3 (range 4) + rowCost w 4 (range 5)

def fits (a b c d : Finset ℕ) (u : Plan × ℕ) : Bool :=
  let w := u.1
  decide (fixed w + rowCost w 2 a + rowCost w 5 b + rowCost w 6 c + rowCost w 7 d ≤ 460) &&
  decide (rowFee w 2 a + rowFee w 5 b + rowFee w 6 c + rowFee w 7 d ≤ u.2)

def central (a b c d : Finset ℕ) : Prop :=
  a = {0,2} ∧ c = {1,2,3,4,5} ∧
   ((b = {1} ∧ d = {2,3,4,5,6}) ∨ (b = {4} ∧ d = {1,2,3,4,5}))

instance (a b c d : Finset ℕ) : Decidable (central a b c d) := by
  unfold central
  infer_instance

def hits (a b c d : Finset ℕ) : Bool :=
  terms.any (fits a b c d) || decide (central a b c d)

def covers (a b : Finset ℕ) : Prop :=
  ∀ c ∈ powersetCard 5 (range 7), ∀ d ∈ powersetCard 5 (range 8), hits a b c d = true

instance (a b : Finset ℕ) : Decidable (covers a b) := by
  unfold covers
  infer_instance

def priced (x : Quad) : Prop := ∀ u ∈ terms, let w := u.1
  Quad.dot ⟨w.r 5,w.r 1,w.r 0,w.r 2⟩ x < w.target29 1 u.2

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hc : strongCount n j ≤ 25)

include hij hj hbad hr hc in
theorem only_central (hp : priced (levels n))
    (h0 : strongMarks n j 0 = range 1) (h1 : strongMarks n j 1 = range 2)
    (h3 : strongMarks n j 3 = range 4) (h4 : strongMarks n j 4 = range 5)
    (hh : hits (strongMarks n j 2) (strongMarks n j 5)
      (strongMarks n j 6) (strongMarks n j 7) = true) :
    central (strongMarks n j 2) (strongMarks n j 5)
      (strongMarks n j 6) (strongMarks n j 7) := by
  rcases Bool.or_eq_true_iff.mp hh with ha|ha
  · obtain ⟨⟨w,L⟩,hw,hf⟩ := List.any_eq_true.mp ha
    have hprice := hp (w,L) hw
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hf
    have hcost := of_decide_eq_true ha
    have hfee := of_decide_eq_true hb
    exfalso
    apply (Nat.not_le_of_lt hprice)
    apply single29 hij hj hbad hr hc w
    · rw [plan_points_sum]
      change ∑ t ∈ range 8, rowCost w t (strongMarks n j t) ≤ 460
      simp only [sum_range_succ,sum_range_zero,zero_add,h0,h1,h3,h4]
      dsimp only [fixed] at hcost
      omega
    · change ∑ t ∈ range 8, rowFee w t (strongMarks n j t) ≤ L
      simp only [sum_range_succ,sum_range_zero,zero_add,h0,h1,h3,h4]
      have hz (t : ℕ) : rowFee w t (range (t+1)) = 0 := by simp [rowFee]
      simpa only [hz,zero_add,add_zero] using hfee
  exact of_decide_eq_true ha

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Twin
