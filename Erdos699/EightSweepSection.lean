module

public import Erdos699.EightSweepAffine
public import Erdos699.EightSweepSound
public import Erdos699.EightDoubleReflect
public import Erdos699.EightDoubleApply

/-! # Reflection and the final finite test for degrees six to eight -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep
open Finset

set_option Elab.async false
set_option maxHeartbeats 2200000

structure Section (d : ℕ) (w : Grid) : Prop where
  shape : ∀ t < 8, ∀ i, t < i → i < 8 → (w.get t).get i = 0
  occupied : w.r0.total+w.r1.total+w.r2.total+w.r5.total = d+1
  pos : ∀ t ∈ ({0,1,2,5} : Finset ℕ), 1 ≤ (w.get t).total
  seven : 7 ≤ d → 2 ≤ w.r0.total
  eight : d = 8 → 4 ≤ w.r0.total+w.r1.total
  free : ∀ t ∈ ([3,4,6,7] : List ℕ), allowedRow t d (w.get t)
  counts : 14 ≤ w.r3.count+w.r4.count+w.r6.count+w.r7.count
  moments : w.r6.first + 2*w.r3.first = 3*w.r4.first ∧
    w.r7.first + 3*w.r3.first = 4*w.r4.first ∧
    w.r7.second + 2*w.r4.second = w.r3.second + 2*w.r6.second
  law : Law d w
  pass : passes d w = true

variable {d : ℕ} {w : Grid}

theorem Section.full (h : Section d w) : w.Full d :=
  fun t ht => (h.free t ht).1

theorem Section.bounds (h : Section d w) : FreeBounds d w.r3 w.r4 w.r6 w.r7 := by
  apply Grid.free_bounds h.pass
  have h0 : w.r0.total = w.r0.a := by
    have hz : ∀ i, 0 < i → i < 8 → w.r0.get i = 0 := h.shape 0 (by decide)
    rw [Row.total_eq]
    exact (sum_eq_single_of_mem 0 (by decide) fun i hi hn =>
      hz i (Nat.pos_of_ne_zero hn) (mem_range.mp hi)).trans rfl
  rw [← h0, reserve]
  split
  · exact h.seven ‹_›
  exact h.pos 0 (by decide)

theorem Section.mirror_free (h : Section d w) :
    ∀ t ∈ ([3,4,6,7] : List ℕ), allowedRow t d (w.mirror.get t) := by
  intro t ht
  have h8 : t < 8 := by simp at ht; omega
  have hh := h.free t ht
  obtain ⟨he,hc,hs,_⟩ := Row.rev_data h8 hh.2.1
  refine ⟨?_, w.mirror_shape t h8, ?_, ?_⟩
  · rw [Grid.get_mirror _ h8, he, hh.1]
  · rw [Grid.get_mirror _ h8, hc]
    exact hh.2.2.1
  intro hd
  rw [Grid.get_mirror _ h8, hs]
  exact hh.2.2.2 hd

theorem Section.mirror (h : Section d w) : Section d w.mirror := by
  have hh (t : ℕ) (ht : t < 8) := Row.rev_data ht (h.shape t ht)
  have h0 := hh 0 (by decide)
  have h1 := hh 1 (by decide)
  have h2 := hh 2 (by decide)
  have h3 := hh 3 (by decide)
  have h4 := hh 4 (by decide)
  have h5 := hh 5 (by decide)
  have h6 := hh 6 (by decide)
  have h7 := hh 7 (by decide)
  simp only [Grid.get] at h0 h1 h2 h3 h4 h5 h6 h7
  refine ⟨w.mirror_shape,?_,?_,?_,?_,h.mirror_free,?_,?_,h.law.mirror,
    Grid.mirror_passes h.pass h.shape h.full⟩
  · simp only [Grid.mirror, h0.1, h1.1, h2.1, h5.1, h.occupied]
  · intro t ht
    have h8 : t < 8 := by simp at ht; omega
    rw [Grid.get_mirror _ h8, (hh t h8).1]
    exact h.pos t ht
  · simpa only [Grid.mirror, h0.1] using h.seven
  · simpa only [Grid.mirror,h0.1,h1.1] using h.eight
  · simpa only [Grid.mirror, h3.2.1, h4.2.1, h6.2.1, h7.2.1] using h.counts
  · have a : w.r3.total = d := h.full 3 (by decide)
    have b : w.r4.total = d := h.full 4 (by decide)
    have c : w.r6.total = d := h.full 6 (by decide)
    have e : w.r7.total = d := h.full 7 (by decide)
    have hm := h.moments
    simp only [Grid.mirror]
    omega
theorem Section.orient (h : Section d w) :
    ∃ v : Grid, Section d v ∧ front v.r3 = true := by
  by_cases hf : front w.r3 = true
  · exact ⟨w,h,hf⟩
  exact ⟨w.mirror,h.mirror,Grid.front_mirror hf⟩


def verified (d : ℕ) : Prop :=
  ((freeRows 3 d).filter front).all (firstRow (lookupSix d) (lookupSeven d) d) = true

theorem reject (h : Section d w) (hc : verified d) : False := by
  obtain ⟨v,hv,hf⟩ := h.orient
  have ha : v.r3 ∈ (freeRows 3 d).filter front :=
    List.mem_filter.mpr ⟨mem_freeRows (by decide) (hv.free 3 (by decide)),hf⟩
  have hs := apply_firstRow (List.all_eq_true.mp hc _ ha)
    (hv.free 4 (by decide)) (mem_lookupSix (hv.free 6 (by decide)))
    (mem_lookupSeven (hv.free 7 (by decide))) hv.counts hv.moments hv.bounds
  exact apply_sweepOccupied (w:=v) hs hv.shape hv.full hv.occupied
    (hv.pos 0 (by decide)) (hv.pos 1 (by decide)) (hv.pos 2 (by decide)) (hv.pos 5 (by decide))
    hv.seven hv.eight hv.pass (hv.law.consistent_true hv.pass)

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
