module

public import Erdos699.EightMultiSingle
public import Erdos699.EightWideLineTrim
public import Erdos699.EightWideLineCross
public import Erdos699.EightDoubleFree

/-!
# Encoding the actual orders as an eight-row triangle

Only orders on the four occupied rows are trimmed. This preserves every
lower jet condition, the exact free sections and the simple free points.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Multi
open MvPolynomial Finset ShortSpan Wide
open Solo (strongMarks strongCount strong_one strong_two strong_split fourteen_free)

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}

def marks (n j : ℕ) (μ : GridPt → ℕ) (t s : ℕ) :=
  if s ∈ strongMarks n j t then μ (t,s) else 0

def toGrid (g : ℕ → ℕ → ℕ) : Grid :=
  ⟨Row.ofFun (g 0),Row.ofFun (g 1),Row.ofFun (g 2),Row.ofFun (g 3),
    Row.ofFun (g 4),Row.ofFun (g 5),Row.ofFun (g 6),Row.ofFun (g 7)⟩

theorem toGrid_entry (g : ℕ → ℕ → ℕ) {t s : ℕ} (ht : t < 8) (hs : s < 8) :
    ((toGrid g).get t).get s = g t s := by
  have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact Row.get_ofFun _ hs

theorem toGrid_total (g : ℕ → ℕ → ℕ) {t : ℕ} (ht : t < 8) :
    ((toGrid g).get t).total = ∑ s ∈ range 8, g t s := by
  rw [Row.total_eq]
  exact sum_congr rfl fun _ hs => toGrid_entry g ht (mem_range.mp hs)

structure Data (n j : ℕ) (F : Biv) (w : Grid) : Prop where
  jets : w.Jets F
  shape : ∀ t < 8, ∀ i, t < i → i < 8 → (w.get t).get i = 0
  counts : ∀ t < 8, (w.get t).count ≤ (strongMarks n j t).card
  exactCount : ∀ t ∈ ([3,4,6,7] : List ℕ), (w.get t).count = (strongMarks n j t).card
  full : w.Full F.totalDegree
  simple : ∀ t ∈ ([3,4,6,7] : List ℕ), ∀ s < 8, (w.get t).get s = 1 →
    (t,s) ∈ simple_points n j F
  occupied : w.r0.total+w.r1.total+w.r2.total+w.r5.total = F.totalDegree+1
  pos : ∀ t ∈ ({0,1,2,5} : Finset ℕ), 1 ≤ (w.get t).total
  seven : 7 ≤ F.totalDegree → 2 ≤ w.r0.total
  eight : F.totalDegree = 8 → 2 ≤ w.r1.total ∨ (2 ≤ w.r2.total ∧ 2 ≤ w.r5.total)

variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (c : Curve n j F μ)
include hij hj hbad

theorem marks_sum (μ : GridPt → ℕ) (t : ℕ) (ht : t < 8) :
    ∑ s ∈ range 8, marks n j μ t s = ∑ s ∈ strongMarks n j t, μ (t,s) := by
  have h : strongMarks n j t ⊆ range 8 := fun s hs => mem_range.mpr
    (point_bounds hij hj hbad (t,s) (mem_points.mpr ⟨ht,hs⟩)).2
  rw [← sum_subset h (f:=fun s => marks n j μ t s) (fun _ _ hs => ite_eq_right hs)]
  exact sum_congr rfl fun _ hs => ite_eq_left hs

include hr c

theorem data_exists : ∃ w : Grid, Data n j F w := by
  let f := marks n j μ
  have hsum (t : ℕ) (ht : t < 8) : ∑ s ∈ range 8, f t s =
      ∑ s ∈ strongMarks n j t, μ (t,s) := marks_sum hij hj hbad μ t ht
  have htot := occupied_more hij hj hbad hr c
  have htot' : F.totalDegree+1 ≤ (∑ s ∈ range 8, f 0 s) + (∑ s ∈ range 8, f 1 s) +
      (∑ s ∈ range 8, f 2 s) + (∑ s ∈ range 8, f 5 s) := by
    rw [hsum 0 (by decide),hsum 1 (by decide),hsum 2 (by decide),hsum 5 (by decide)]
    simpa [sum_insert,add_assoc] using htot
  have hp (t : ℕ) (ht : t ∈ ({0,1,2,5} : Finset ℕ)) : 1 ≤ ∑ s ∈ range 8, f t s := by
    have ht' : t < 8 := by simp at ht; omega
    rw [hsum _ ht']
    obtain ⟨s,hs⟩ := card_pos.mp (strong_one hij hj hbad hr ht')
    exact (c.pos (t,s) (mem_points.mpr ⟨ht',hs⟩)).trans_le
      (single_le_sum (f:=fun s => μ (t,s)) (fun _ _ => Nat.zero_le _) hs)
  obtain ⟨g,hg,hfree,ho,hpos,h7,h8⟩ := trim f c.lo htot' hp
    (by rw [hsum 0 (by decide)]; exact origin hij hj hbad hr c)
    (by rw [hsum 1 (by decide),hsum 2 (by decide),hsum 5 (by decide)]
        exact other_rows hij hj hbad hr c)
  let w := toGrid g
  have entry {t s : ℕ} (ht : t < 8) (hs : s < 8) : (w.get t).get s = g t s :=
    toGrid_entry g ht hs
  have total {t : ℕ} (ht : t < 8) : (w.get t).total = ∑ s ∈ range 8, g t s :=
    toGrid_total g ht
  have use_mark (t : ℕ) (ht : t < 8) (s : ℕ) (hs : s < 8) (hne : (w.get t).get s ≠ 0) :
      (t,s) ∈ points n j ∧ (w.get t).get s ≤ μ (t,s) := by
    have hh := hg t s
    rw [entry ht hs] at hne ⊢
    unfold f marks at hh
    split at hh
    next hm => exact ⟨mem_points.mpr ⟨ht,hm⟩,hh⟩
    exact False.elim (hne (Nat.eq_zero_of_le_zero hh))
  have sub (t : ℕ) (ht : t < 8) :
      ((range 8).filter fun s => (w.get t).get s ≠ 0) ⊆ strongMarks n j t := by
    intro s hs
    obtain ⟨hs,hne⟩ := mem_filter.mp hs
    exact (mem_points.mp (use_mark t ht s (mem_range.mp hs) hne).1).2
  refine ⟨w,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht s hs e he
    obtain ⟨hm,hle⟩ := use_mark t ht s hs (by omega)
    exact c.lower (t,s) hm e (he.trans_le hle)
  · intro t ht s hts hs
    by_contra h
    have hm := (mem_points.mp (use_mark t ht s hs h).1).2
    exact hts.not_ge (Quartic025.mark_le hij hj hbad ht (mem_filter.mp hm).1)
  · intro t ht
    rw [Row.count_eq]
    exact card_le_card (sub t ht)
  · intro t ht
    have ht' : t < 8 := by simp at ht; omega
    rw [Row.count_eq]
    apply congrArg Finset.card
    apply Subset.antisymm (sub t ht')
    intro s hs
    have hm : (t,s) ∈ points n j := mem_points.mpr ⟨ht',hs⟩
    have hs' : s < 8 := (point_bounds hij hj hbad (t,s) hm).2
    refine mem_filter.mpr ⟨mem_range.mpr hs',?_⟩
    rw [entry ht' hs',hfree t ht]
    exact (show f t s = μ (t,s) from ite_eq_left hs).symm ▸ (c.pos _ hm).ne'
  · intro t ht
    have ht' : t < 8 := by simp at ht; omega
    rw [total ht',hfree t ht,hsum _ ht']
    exact free_full hij hj hbad hr c (by simpa using ht)
  · intro t ht s hs he
    have ht' : t < 8 := by simp at ht; omega
    have hm := (use_mark t ht' s hs (by omega)).1
    have hu := (mem_points.mp hm).2
    rw [entry ht' hs,hfree t ht,show f t s = μ (t,s) from ite_eq_left hu] at he
    obtain ⟨e,hmem,hle⟩ := c.upper (t,s) hm
    exact mem_simple_points.mpr ⟨hm,e,hmem,hle.trans he.le⟩
  · rw [← total (t:=0) (by decide),← total (t:=1) (by decide),← total (t:=2) (by decide),
        ← total (t:=5) (by decide)] at ho
    exact ho
  · intro t ht
    rw [total (by simp at ht; omega)]
    exact hpos _ ht
  · exact fun hd => (h7 hd).trans_eq (total (t:=0) (by decide)).symm
  · intro hd
    rw [← total (t:=1) (by decide),← total (t:=2) (by decide),← total (t:=5) (by decide)] at h8
    exact h8 hd

end Erdos699.Peaks.Eight.Quint.Multi
