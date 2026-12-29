module

public import Erdos699.EightDoubleMirror
public import Erdos699.EightDoubleSound
public import Erdos699.EightWideLineBridge

/-!
# Necessary grid conditions and their reflected form

Reflection in row t sends s to t−s. It leaves the number of marks and the
number of simple marks unchanged. The first two moments transform by
the binomial formulas, preserving their affine and quadratic identities.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide
open Finset

set_option Elab.async false
set_option maxHeartbeats 2800000

structure Candidate (d : ℕ) (w : Grid) : Prop where
  shape : ∀ t < 8, ∀ i, t < i → i < 8 → (w.get t).get i = 0
  occupied : w.r0.total+w.r1.total+w.r2.total+w.r5.total = d+1
  pos : ∀ t ∈ ({0,1,2,5} : Finset ℕ), 1 ≤ (w.get t).total
  seven : 7 ≤ d → 2 ≤ w.r0.total
  eight : d = 8 → 2 ≤ w.r1.total ∨ (2 ≤ w.r2.total ∧ 2 ≤ w.r5.total)
  totalCount : w.r3.count+w.r4.count+w.r6.count+w.r7.count+
    w.r0.count+w.r1.count+w.r2.count+w.r5.count ≤ 21
  free : ∀ t ∈ ([3,4,6,7] : List ℕ), allowedRow t d (w.get t)
  counts : 14 ≤ w.r3.count+w.r4.count+w.r6.count+w.r7.count ∧
    w.r3.count+w.r4.count+w.r6.count+w.r7.count ≤ 17
  moments : w.r6.first + 2*w.r3.first = 3*w.r4.first ∧
    w.r7.first + 3*w.r3.first = 4*w.r4.first ∧
    w.r7.second + 2*w.r4.second = w.r3.second + 2*w.r6.second
  pattern : d = 8 → simplePattern w.r3 w.r4 w.r6 w.r7 = true
  pass : passes d w = true

theorem Row.rev_data {r : Row} {t : ℕ} (ht : t < 8) (hz : ∀ i, t < i → i < 8 → r.get i = 0) :
    (r.rev t).total = r.total ∧ (r.rev t).count = r.count ∧
    (r.rev t).singles = r.singles ∧ (r.rev t).first + r.first = t*r.total ∧
    (r.rev t).second + 2*t*r.first = r.second + t*t*r.total := by
  have h1 : t < 1 → r.b = 0 := fun h => hz 1 h (by decide)
  have h2 : t < 2 → r.c = 0 := fun h => hz 2 h (by decide)
  have h3 : t < 3 → r.d = 0 := fun h => hz 3 h (by decide)
  have h4 : t < 4 → r.e = 0 := fun h => hz 4 h (by decide)
  have h5 : t < 5 → r.f = 0 := fun h => hz 5 h (by decide)
  have h6 : t < 6 → r.g = 0 := fun h => hz 6 h (by decide)
  have h7 : t < 7 → r.h = 0 := fun h => hz 7 h (by decide)
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp at h1 h2 h3 h4 h5 h6 h7
    simp [Row.rev, Row.ofFun, Row.get, Row.total, Row.count, Row.singles, Row.first,
      Row.second, *]
  all_goals omega

variable {d : ℕ} {w : Grid}

theorem Candidate.full (h : Candidate d w) : w.Full d :=
  fun t ht => (h.free t ht).1

theorem Candidate.bounds (h : Candidate d w) : FreeBounds d w.r3 w.r4 w.r6 w.r7 := by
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

theorem Grid.mirror_shape (w : Grid) :
    ∀ t < 8, ∀ i, t < i → i < 8 → (w.mirror.get t).get i = 0 := by
  intro t ht i hi hi8
  rw [Grid.get_mirror _ ht, Row.get_rev _ hi8, ite_eq_right hi.not_ge]

theorem Candidate.mirror_free (h : Candidate d w) :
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

end Erdos699.Peaks.Eight.Quint.Wide
