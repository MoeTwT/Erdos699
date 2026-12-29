module

public import Erdos699.EightDoubleReflect
public import Erdos699.EightWideLineMirror

/-! # It is enough to check one orientation of each reflected grid -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxHeartbeats 1800000

variable {d : ℕ} {w : Grid}

theorem Candidate.mirror (h : Candidate d w) : Candidate d w.mirror := by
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
  refine ⟨w.mirror_shape, ?_, ?_, ?_, ?_, ?_, h.mirror_free, ?_, ?_, ?_,
    Grid.mirror_passes h.pass h.shape h.full⟩
  · simp only [Grid.mirror, h0.1, h1.1, h2.1, h5.1, h.occupied]
  · intro t ht
    have h8 : t < 8 := by simp at ht; omega
    rw [Grid.get_mirror _ h8, (hh t h8).1]
    exact h.pos t ht
  · simpa only [Grid.mirror, h0.1] using h.seven
  · simpa only [Grid.mirror, h1.1, h2.1, h5.1] using h.eight
  · simpa only [Grid.mirror, h0.2.1, h1.2.1, h2.2.1, h3.2.1, h4.2.1,
      h5.2.1, h6.2.1, h7.2.1] using h.totalCount
  · simpa only [Grid.mirror, h3.2.1, h4.2.1, h6.2.1, h7.2.1] using h.counts
  · have a : w.r3.total = d := h.full 3 (by decide)
    have b : w.r4.total = d := h.full 4 (by decide)
    have c : w.r6.total = d := h.full 6 (by decide)
    have e : w.r7.total = d := h.full 7 (by decide)
    have hm := h.moments
    simp only [Grid.mirror]
    omega
  · intro he
    simpa only [Grid.mirror, simplePattern, h3.2.2.1, h4.2.2.1, h6.2.2.1,
      h7.2.2.1] using h.pattern he

theorem Candidate.orient (h : Candidate d w) :
    ∃ v : Grid, Candidate d v ∧ front v.r3 = true := by
  by_cases hf : front w.r3 = true
  · exact ⟨w,h,hf⟩
  exact ⟨w.mirror,h.mirror,Grid.front_mirror hf⟩

end Erdos699.Peaks.Eight.Quint.Wide
