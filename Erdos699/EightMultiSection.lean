module

public import Erdos699.EightMultiGrid
public import Erdos699.EightDoubleApply
public import Erdos699.EightDoublePattern
public import Erdos699.EightMoreComplete

/-! # Necessary conditions for the four free sections -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Multi
open Finset ShortSpan Wide
open Solo (strongMarks strongCount strong_one strong_two strong_split fourteen_free)

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} {F : Biv} {μ : GridPt → ℕ} {w : Grid}

theorem total_count (hw : Data n j F w) (hcount : strongCount n j ≤ 21) :
    w.r3.count+w.r4.count+w.r6.count+w.r7.count+w.r0.count+w.r1.count+
      w.r2.count+w.r5.count ≤ 21 := by
  have h : ∑ t ∈ range 8, (w.get t).count ≤ 21 :=
    (sum_le_sum fun t ht => hw.counts t (mem_range.mp ht)).trans hcount
  simp only [sum_range_succ,sum_range_zero,Nat.zero_add,Grid.get] at h
  omega

theorem unoccupied (c : Curve n j F μ) (hw : Data n j F w) (hcount : strongCount n j ≤ 21)
    (h : occupied F.totalDegree w.r3 w.r4 w.r6 w.r7 = true) : False :=
  apply_occupied (w:=w) h hw.shape hw.occupied (hw.pos 0 (by decide))
    (hw.pos 1 (by decide)) (hw.pos 2 (by decide)) (hw.pos 5 (by decide)) hw.seven hw.eight
    (total_count hw hcount) (Grid.passes_true c.prime rfl ((by decide : 2 ≤ 6).trans c.lo)
      hw.jets hw.full)

variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (c : Curve n j F μ)
    (hw : Data n j F w) (hcount : strongCount n j ≤ 21)
include hij hj hbad hr c hw hcount

theorem allowed_free {t : ℕ} (ht : t ∈ ([3,4,6,7] : List ℕ)) :
    allowedRow t F.totalDegree (w.get t) := by
  refine ⟨hw.full t ht,hw.shape t (by simp at ht; omega),?_,?_⟩
  · rw [hw.exactCount _ ht]
    exact strong_two hij hj hbad hr (by simpa using ht)
  · intro hd
    refine Row.singles_zero fun s hs he => ?_
    have hm := hw.simple _ ht s hs he
    rw [nine_no_simple hij hj hbad hcount c.prime hd c.height c.root] at hm
    exact notMem_empty _ hm

omit c hcount in
theorem counts (hc : strongCount n j ≤ 21) :
    14 ≤ w.r3.count+w.r4.count+w.r6.count+w.r7.count ∧
      w.r3.count+w.r4.count+w.r6.count+w.r7.count ≤ 17 := by
  have h4 : 4 ≤ ∑ t ∈ ({0,1,2,5} : Finset ℕ), (strongMarks n j t).card := by
    apply le_trans (b:=∑ _t ∈ ({0,1,2,5} : Finset ℕ), 1) (by decide +kernel)
    exact sum_le_sum fun t ht => strong_one hij hj hbad hr (by simp at ht; omega)
  have htotal := hc
  rw [strong_split] at htotal
  have hi : (∑ t ∈ ({3,4,6,7} : Finset ℕ), (strongMarks n j t).card) ≤ 17 := by omega
  have hc (t : ℕ) (ht : t ∈ ([3,4,6,7] : List ℕ)) := hw.exactCount t ht
  have hs3 : w.r3.count = _ := hc 3 (by decide)
  have hs4 : w.r4.count = _ := hc 4 (by decide)
  have hs6 : w.r6.count = _ := hc 6 (by decide)
  have hs7 : w.r7.count = _ := hc 7 (by decide)
  rw [hs3,hs4,hs6,hs7]
  simpa [sum_insert,add_assoc] using And.intro (fourteen_free hij hj hbad hr) hi

omit hr in
theorem pattern (he : F.totalDegree = 8) :
    simplePattern w.r3 w.r4 w.r6 w.r7 = true := by
  have hs : Rich (simple_points n j F) := by
    intro T ht
    simpa only [he,show 10-8 = 2 by decide] using
      residual_avoiding hij hj hbad hcount c.prime (he.le.trans (by decide)) c.height c.root ht
  exact hs.pattern (w:=w) hw.simple

end Erdos699.Peaks.Eight.Quint.Multi
