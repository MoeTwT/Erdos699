module

public import Erdos699.EightEarly37
public import Erdos699.EightTriple
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Jointly pricing the coordinate drops in several capped inequalities

The last exclusion in column nine combines rows, or charges the distance
to a cap for a single row. Here each row needs only its own deficit.
Truncate every contribution at that deficit before combining the rows.
A single univariate estimate then prices all rows at the same coordinate.
-/

@[expose] public section
namespace Erdos699.CappedCombination
open Finset

variable {ι ρ : Type*}

/-- A sum covering e still covers e after capping every summand at e. -/
theorem truncate (s : Finset ι) (z : ι → ℕ) {e : ℕ} (h : e ≤ ∑ i ∈ s, z i) :
    e ≤ ∑ i ∈ s, min e (z i) := by
  by_cases hbig : ∃ i ∈ s, e ≤ z i
  · obtain ⟨i, hi, hz⟩ := hbig
    exact (le_min le_rfl hz).trans (single_le_sum (f := fun j => min e (z j))
      (fun _ _ => Nat.zero_le _) hi)
  · refine h.trans (sum_le_sum fun i hi => le_min ?_ le_rfl)
    exact le_of_not_ge (fun hz => hbig ⟨i, hi, hz⟩)

/-- The score f r i can be any natural-valued function, for example
min (w r i * t) (cap r i). A lower corner can narrow the price checks.
Each e r is a certified deficit at the upper corner A. -/
theorem combine (s : Finset ι) (rows : Finset ρ)
    (f : ρ → ι → ℕ → ℕ) (lo A x m : ι → ℕ) (e k : ρ → ℕ)
    (hx : ∀ i ∈ s, lo i ≤ x i ∧ x i ≤ A i)
    (hr : ∀ r ∈ rows, e r + ∑ i ∈ s, f r i (x i) ≤ ∑ i ∈ s, f r i (A i))
    (price : ∀ i ∈ s, ∀ t, lo i ≤ t → t ≤ A i →
      ∑ r ∈ rows, k r * min (e r) (f r i (A i) - f r i t) ≤ m i * (A i - t)) :
    (∑ i ∈ s, m i * x i) + (∑ r ∈ rows, k r * e r) ≤ ∑ i ∈ s, m i * A i := by
  let z (r : ρ) (i : ι) := f r i (A i) - f r i (x i)
  have hd (r : ρ) (h : r ∈ rows) : e r ≤ ∑ i ∈ s, z r i := by
    have hh : ∑ i ∈ s, f r i (A i) ≤ (∑ i ∈ s, z r i) + ∑ i ∈ s, f r i (x i) := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun i _ => by unfold z; omega
    exact Nat.le_of_add_le_add_right ((hr r h).trans hh)
  have hg : (∑ r ∈ rows, k r * e r) ≤ ∑ i ∈ s, m i * (A i - x i) := by
    calc
      _ ≤ ∑ r ∈ rows, ∑ i ∈ s, k r * min (e r) (z r i) := by
        refine sum_le_sum fun r h => ?_
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (truncate s _ (hd r h))
      _ = ∑ i ∈ s, ∑ r ∈ rows, k r * min (e r) (z r i) := sum_comm
      _ ≤ _ := sum_le_sum fun i h => price i h _ (hx i h).1 (hx i h).2
  refine (Nat.add_le_add le_rfl hg).trans ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun i h => by rw [← Nat.mul_add, Nat.add_sub_of_le (hx i h).2]

namespace Pair
open Peaks Peaks.Nine Peaks.Eight.Pair37

set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000000000

private def cap (r p : ℕ) : ℕ :=
  match r with
  | 1 => if p = 3 then 887366 else 971622
  | 4 => if p = 3 then 898575 else 919588
  | 11 => if p = 3 then 939021 else 869999
  | _ => if p = 3 then 958554 else 727642

private def deficit : ℕ → ℕ
  | 1 => 9347
  | 4 => 14863
  | 11 => 4797
  | _ => 439

private def multiplier : ℕ → ℕ
  | 1 => 13
  | 4 => 25
  | 11 => 32
  | _ => 750

/-- Four of the column-eight estimates alone give the optimal weighted bound
over their box. The multipliers price drops in coordinates 3 and 7 at 8 and 6. -/
theorem bound {b d : ℕ} (hb : b ≤ 999999) (hd : d ≤ 999999)
    (h1 : min b 887366 + min d 971622 < 1849642)
    (h4 : min b 898575 + min d 919588 < 1803301)
    (h11 : min b 939021 + min d 869999 < 1804224)
    (h12 : min b 958554 + min d 727642 < 1685758) :
    4*b + 3*d ≤ 6512073 := by
  have h := combine ({3,7} : Finset ℕ) ({1,4,11,12} : Finset ℕ)
    (fun r p t => min t (cap r p)) (fun _ => 0) (fun _ => 999999)
    (fun p => if p = 3 then b else d) (fun p => if p = 3 then 8 else 6)
    deficit multiplier
  have hsum : 8*b + 6*d + 975840 ≤ 13999986 := by
    apply h
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [hb, hd]
    · intro r hr
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        simp [cap, deficit] <;> omega
    · intro p hp t _ ht
      clear h1 h4 h11 h12 hb hd
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;>
        simp [cap, deficit, multiplier] <;> omega
  omega

/-- Sharpness is for the four inequalities only. No exceptional row is asserted. -/
theorem attained :
    let b := 878019
    let d := 999999
    b ≤ 999999 ∧ d ≤ 999999 ∧
    min b 887366 + min d 971622 < 1849642 ∧
    min b 898575 + min d 919588 < 1803301 ∧
    min b 939021 + min d 869999 < 1804224 ∧
    min b 958554 + min d 727642 < 1685758 ∧
    4*b + 3*d = 6512073 := by decide +kernel

/-- The weighted projection holds for the actual levels at width eight. -/
theorem eight {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    4 * low 8 1000000 n 3 + 3 * low 8 1000000 n 7 ≤ 6512073 := by
  have h1 := cut1_holds hn hn14
  have h4 := cut4_holds hn hn14
  have h11 := cut11_holds hn hn14
  have h12 := cut12_holds hn hn14
  simp only [cut1, cut4, cut11, cut12, cut, Combine.Row.holds, Combine.Row.value,
    one_mul, zero_mul, min_self, Nat.add_zero, Nat.zero_add] at h1 h4 h11 h12
  have h := levels_max ((show 9 ≤ 14 by decide).trans hn14)
  have hu := bound h.2.1 h.2.2.2 h1 h4 h11 h12
  exact (Nat.add_le_add (Nat.mul_le_mul_left 4 (Eight.low89 (by decide : 0 < 3)))
    (Nat.mul_le_mul_left 3 (Eight.low89 (by decide : 0 < 7)))).trans hu


/-- The original twelve constraints, without any hypothesis that the
vector is realized by prime powers. -/
def feasible (b d : ℕ) : Prop :=
  b ≤ 999999 ∧ d ≤ 999999 ∧
  ∀ r ∈ [cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9, cut10, cut11, cut12],
    r.holds ⟨0,b,0,d⟩

/-- Each vertex is feasible, so no smaller support function can follow
from the twelve inequalities and these two coordinate bounds alone. -/
theorem vertices : feasible 878019 999999 ∧ feasible 958115 863339 ∧
    feasible 999999 683970 := by
  unfold feasible Combine.Row.holds
  decide +kernel

/-- The exact maximum of every nonnegative linear objective. -/
def support (u v : ℕ) :=
  max (u*878019+v*999999) (max (u*958115+v*863339) (u*999999+v*683970))

theorem envelope {b d : ℕ} (hb : b ≤ 999999) (hd : d ≤ 999999)
    (h1 : min b 887366 + min d 971622 < 1849642)
    (h3 : min b 1000000 + min d 711571 < 1683970)
    (h4 : min b 898575 + min d 919588 < 1803301)
    (h10 : min b 951999 + min d 882024 < 1815339)
    (h12 : min b 958554 + min d 727642 < 1685758) (u v : ℕ) :
    u*b + v*d ≤ support u v := by
  have hL : 136660*b + 80096*d ≤ 200085996444 := by omega
  have hR : 179369*b + 41884*d ≤ 208016220111 := by omega
  unfold support
  rcases le_total b 878019 with h | h
  · exact le_max_of_le_left (Nat.add_le_add (Nat.mul_le_mul_left u h) (Nat.mul_le_mul_left v hd))
  rcases le_total b 958115 with t | t
  · rcases le_total (u*80096) (v*136660) with z | z
    · apply le_max_of_le_left
      nlinarith only [Nat.mul_le_mul_left v hL, Nat.mul_le_mul_right (b-878019) z, h, Nat.sub_add_cancel h]
    · apply le_max_of_le_right
      apply le_max_of_le_left
      nlinarith only [Nat.mul_le_mul_left v hL, Nat.mul_le_mul_right (958115-b) z, t, Nat.sub_add_cancel t]
  · apply le_max_of_le_right
    rcases le_total (u*41884) (v*179369) with z | z
    · apply le_max_of_le_left
      nlinarith only [Nat.mul_le_mul_left v hR, Nat.mul_le_mul_right (b-958115) z, t, Nat.sub_add_cancel t]
    · apply le_max_of_le_right
      nlinarith only [Nat.mul_le_mul_left v hR, Nat.mul_le_mul_right (999999-b) z, hb, Nat.sub_add_cancel hb]

theorem eight_support {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) (u v : ℕ) :
    u * low 8 1000000 n 3 + v * low 8 1000000 n 7 ≤ support u v := by
  have h1 := cut1_holds hn hn14
  have h3 := cut3_holds hn hn14
  have h4 := cut4_holds hn hn14
  have h10 := cut10_holds hn hn14
  have h12 := cut12_holds hn hn14
  simp only [cut1, cut3, cut4, cut10, cut12, cut, Combine.Row.holds, Combine.Row.value,
    one_mul, zero_mul, min_self, Nat.add_zero, Nat.zero_add] at h1 h3 h4 h10 h12
  have h := levels_max ((show 9 ≤ 14 by decide).trans hn14)
  have hu := envelope h.2.1 h.2.2.2 h1 h3 h4 h10 h12 u v
  exact (Nat.add_le_add (Nat.mul_le_mul_left u (Eight.low89 (by decide : 0 < 3)))
    (Nat.mul_le_mul_left v (Eight.low89 (by decide : 0 < 7)))).trans hu

end Pair
end Erdos699.CappedCombination
