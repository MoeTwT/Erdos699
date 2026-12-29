module

public import Erdos699.EightHighCounts
import all Erdos699.EightMoreFastProof

/-! # Assigning a row pattern to every configuration -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Finset Nine Wide
set_option Elab.async false
set_option maxHeartbeats 3000000

structure InShape (d : ℕ) (w : Grid) (s : Shape) : Prop where
  a : w.r3.count = 4
  b : w.r4.count = s.b
  c : w.r6.count = s.c
  e : w.r7.count = s.e
  slack : overflow (threshold d) d w.r3 + overflow (threshold d) d w.r4 +
    overflow (threshold d) d w.r6 + overflow (threshold d) d w.r7 ≤ s.slack

private theorem base_anti (q m : ℕ) {u v : ℕ} (h : u ≤ v) : base q m v ≤ base q m u :=
  max_le_max (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ h) _)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ h) _)

theorem assign {w : Grid} {d : ℕ} {v : Quad}
    (hd : d ∈ upperDegrees) (hv : v ∈ targets d) (h : Config d v w) :
    ∃ s ∈ shapes d v, InShape d w s := by
  obtain ⟨_,h0,h5,h1,h2⟩ := good_target hd hv
  have hlo : 1 ≤ d := by simp [upperDegrees] at hd; omega
  have counts (t : ℕ) (ht : t < 8) (hm : 1 ≤ totalAt d v t) :
      1 ≤ (w.get t).count ∧ (w.get t).count ≤ t+1 := by
    refine ⟨positive_count (hm.trans_eq (h.rows t ht).symm),?_⟩
    rw [Row.count_eq]
    refine le_trans (b:= (range (t+1)).card) (card_le_card ?_) (card_range _).le
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_gt
      fun hti => hn (h.shape t ht i hti (mem_range.mp hi))))
  let q := threshold d
  have low (t : ℕ) (ht : t < 8) :
      base q (totalAt d v t) (w.get t).count ≤ load q (w.get t) := by
    rw [← h.rows t ht]
    exact base_le _ _
  have c0 : 1 ≤ w.r0.count ∧ w.r0.count ≤ 1 :=
    counts 0 (by decide) (by change 1 ≤ v.c;omega)
  have l0 : base q v.c w.r0.count ≤ load q w.r0 := low 0 (by decide)
  have c1 : 1 ≤ w.r1.count ∧ w.r1.count ≤ 2 :=
    counts 1 (by decide) h1
  have l1 : base q v.b w.r1.count ≤ load q w.r1 := low 1 (by decide)
  have c2 : 1 ≤ w.r2.count ∧ w.r2.count ≤ 3 :=
    counts 2 (by decide) h2
  have l2 : base q v.d w.r2.count ≤ load q w.r2 := low 2 (by decide)
  have c3 : 1 ≤ w.r3.count ∧ w.r3.count ≤ 4 :=
    counts 3 (by decide) hlo
  have l3 : base q d w.r3.count ≤ load q w.r3 := low 3 (by decide)
  have c4 : 1 ≤ w.r4.count ∧ w.r4.count ≤ 5 :=
    counts 4 (by decide) hlo
  have l4 : base q d w.r4.count ≤ load q w.r4 := low 4 (by decide)
  have c5 : 1 ≤ w.r5.count ∧ w.r5.count ≤ 6 :=
    counts 5 (by decide) h5
  have l5 : base q v.a w.r5.count ≤ load q w.r5 := low 5 (by decide)
  have c6 : 1 ≤ w.r6.count ∧ w.r6.count ≤ 7 :=
    counts 6 (by decide) hlo
  have l6 : base q d w.r6.count ≤ load q w.r6 := low 6 (by decide)
  have c7 : 1 ≤ w.r7.count ∧ w.r7.count ≤ 8 :=
    counts 7 (by decide) hlo
  have l7 : base q d w.r7.count ≤ load q w.r7 := low 7 (by decide)
  let n := 24-(w.r3.count+w.r4.count+w.r6.count+w.r7.count)
  have hsum := h.count
  unfold foldGrid at hsum
  have hc : w.r0.count = 1 := by omega
  rw [hc] at l0
  have ho : occupiedMin q v n ≤ load q w.r0 + load q w.r1 + load q w.r2 + load q w.r5 := by
    refine (min_occ q v n c1 c2).trans ?_
    have hn : w.r1.count + w.r2.count + 2 ≤ n := by unfold n;omega
    have hn' : w.r5.count ≤ n-1-w.r1.count-w.r2.count := by unfold n;omega
    rw [occCost,ite_eq_left hn]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add l0 l1) l2)
      ((base_anti _ _ hn').trans l5)
  have hl := h.energy
  change foldGrid (load q) w ≤ small d v at hl
  unfold foldGrid at hl
  have hle : required d v w.r3.count w.r4.count w.r6.count w.r7.count +
      (overflow q d w.r3 + overflow q d w.r4 + overflow q d w.r6 + overflow q d w.r7) ≤
      small d v := by
    change base q d w.r3.count + base q d w.r4.count + base q d w.r6.count +
      base q d w.r7.count + occupiedMin q v n + _ ≤ _
    unfold overflow
    clear * - l3 l4 l6 l7 ho hl
    omega
  obtain ⟨ha,hb⟩ := choose_shape hd hv c3 c4 c6 c7 ((Nat.le_add_right _ _).trans hle)
  exact ⟨_,hb,ha,rfl,rfl,rfl,by dsimp only;unfold q at hle;clear * - hle;omega⟩

end Erdos699.Peaks.Eight.Quint.Geo.High
