module

public import Erdos699.EightNonicScan
public import Erdos699.EightGeoOrders
public import Erdos699.EightMultiGrid

/-!
# The nonic order and counting estimates on the untrimmed grid

All twenty-two positive orders are retained. The octic intersection
bound controls the total order and the number of simple points together.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Nonic
open Wide MvPolynomial Finset ShortSpan
open Solo (strongMarks strongCount strong_one)

set_option Elab.async false
set_option maxHeartbeats 1800000

structure Conditions (w : Grid) : Prop where
  shape : ∀ t < 8, ∀ i, t < i → i < 8 → (w.get t).get i = 0
  counts : support w = 22
  full : w.Full 9
  pos : ∀ t ∈ ({0,1,2,5} : Finset ℕ), 1 ≤ (w.get t).total
  origin : 2 ≤ w.r0.total
  occupied : 10 ≤ w.r0.total+w.r1.total+w.r2.total+w.r5.total
  defect : 2 * (w.r0.total+w.r1.total+w.r2.total+w.r5.total) + singles w ≤ 22
  moments : w.r6.first + 2*w.r3.first = 3*w.r4.first ∧
    w.r7.first + 3*w.r3.first = 4*w.r4.first ∧
    w.r7.second + 2*w.r4.second = w.r3.second + 2*w.r6.second
  pass : passes 9 w = true

private theorem sum_points (n j : ℕ) (f : GridPt → ℕ) :
    (∑ p ∈ points n j, f p) =
      ∑ t ∈ range 8, ∑ s ∈ strongMarks n j t, f (t,s) := by
  rw [points, sum_image, sum_sigma]
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
  have ha : a = c := congrArg Prod.fst h
  have hb : b = d := congrArg Prod.snd h
  rw [ha,hb]

private theorem simple_eq (r : Row) :
    r.singles = ∑ s ∈ range 8, if r.get s = 1 then 1 else 0 := by
  simp [Row.singles,Row.get,sum_range_succ]

theorem data {n j : ℕ} {F : Biv} {μ : GridPt → ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : strongCount n j = 22)
    (hf : Prime F) (hd : F.totalDegree = 9)
    (hm : ∀ p ∈ points n j, ∀ e : Exp2, e 0 + e 1 < μ p →
      (shiftAt (center p) F).coeff e = 0)
    (hpos : ∀ p ∈ points n j, 0 < μ p)
    (hfree : ∀ t ∈ ({3,4,6,7} : Finset ℕ), (∑ s ∈ strongMarks n j t, μ (t,s)) = 9)
    (hocc : 10 ≤ ∑ t ∈ ({0,1,2,5} : Finset ℕ), ∑ s ∈ strongMarks n j t, μ (t,s))
    (horigin : 2 ≤ ∑ s ∈ strongMarks n j 0, μ (0,s)) :
    Conditions (Multi.toGrid (Multi.marks n j μ)) := by
  let w := Multi.toGrid (Multi.marks n j μ)
  have entry (t s : ℕ) (ht : t < 8) (hs : s < 8) :
      (w.get t).get s = if s ∈ strongMarks n j t then μ (t,s) else 0 :=
    Multi.toGrid_entry _ ht hs
  have tot (t : ℕ) (ht : t < 8) : (w.get t).total =
      ∑ s ∈ strongMarks n j t, μ (t,s) :=
    (Multi.toGrid_total _ ht).trans (Multi.marks_sum hij hj hbad μ t ht)
  have used (t : ℕ) (ht : t < 8) (s : ℕ) (hs : s < 8) (h : (w.get t).get s ≠ 0) :
      (t,s) ∈ points n j ∧ (w.get t).get s = μ (t,s) := by
    rw [entry t s ht hs] at h ⊢
    split
    next hv => exact ⟨mem_points.mpr ⟨ht,hv⟩,rfl⟩
    next hv => exact (h (ite_eq_right hv)).elim
  have jets : w.Jets F := by
    intro t ht s hs e he
    obtain ⟨hp,heq⟩ := used t ht s hs (by omega)
    exact hm _ hp e (he.trans_eq heq)
  have full : w.Full 9 := by
    intro t ht
    rw [tot t (by simp at ht; omega)]
    exact hfree t (by simpa using ht)
  have single (t : ℕ) (ht : t < 8) : (w.get t).singles =
      ∑ s ∈ strongMarks n j t, (2 - μ (t,s)) := by
    have sub : strongMarks n j t ⊆ range 8 := fun s hs => mem_range.mpr
      (point_bounds hij hj hbad (t,s) (mem_points.mpr ⟨ht,hs⟩)).2
    rw [simple_eq, ← sum_subset sub (f:=fun s => if (w.get t).get s = 1 then 1 else 0)
      (by intro s hs hn; rw [entry t s ht (mem_range.mp hs),ite_eq_right hn];rfl)]
    refine sum_congr rfl fun s hs => ?_
    rw [entry t s ht (mem_range.mp (sub hs)),ite_eq_left hs]
    have hp := hpos (t,s) (mem_points.mpr ⟨ht,hs⟩)
    split <;> omega
  have occ : 10 ≤ w.r0.total+w.r1.total+w.r2.total+w.r5.total := by
    have ht : 10 ≤ ∑ t ∈ ({0,1,2,5} : Finset ℕ), (w.get t).total :=
      hocc.trans_eq (sum_congr rfl (fun t ht => (tot t (by simp at ht; omega)).symm))
    simpa [Grid.get,add_assoc] using ht
  have htotal : (∑ p ∈ points n j, μ p) =
      36 + (w.r0.total+w.r1.total+w.r2.total+w.r5.total) := by
    rw [sum_points, ← sum_congr (s₁ := range 8) rfl (fun t ht => tot t (mem_range.mp ht))]
    have a : w.r3.total = 9 := full 3 (by decide)
    have b : w.r4.total = 9 := full 4 (by decide)
    have c : w.r6.total = 9 := full 6 (by decide)
    have d : w.r7.total = 9 := full 7 (by decide)
    simp only [sum_range_succ,sum_range_zero,Grid.get]
    omega
  have hsing : (∑ p ∈ points n j, (2 - μ p)) = singles w := by
    rw [sum_points, ← sum_congr (s₁ := range 8) rfl (fun t ht => single t (mem_range.mp ht))]
    simp only [sum_range_succ,sum_range_zero,Grid.get,singles]
    omega
  have hdef := Geo.nine (μ := μ) (P := points n j) hf hd ((points_card n j).trans hc) hm
    (by rw [htotal]; clear * - occ; omega)
  rw [htotal,hsing] at hdef
  refine ⟨?_,?_,full,?_,horigin.trans_eq (tot 0 (by decide)).symm,occ,?_,
    Grid.free_moments hf hd (by decide) jets full,Grid.passes_true hf hd (by decide) jets full⟩
  · intro t ht s hts hs
    by_contra h
    have hs' := (mem_points.mp (used t ht s hs h).1).2
    exact hts.not_ge (Quartic025.mark_le hij hj hbad ht (mem_filter.mp hs').1)
  · have cnt (t : ℕ) (ht : t < 8) : (w.get t).count = (strongMarks n j t).card := by
      rw [Row.count_eq]
      apply congrArg Finset.card
      ext s
      constructor
      · intro hs
        obtain ⟨ha,hb⟩ := mem_filter.mp hs
        exact (mem_points.mp (used t ht s (mem_range.mp ha) hb).1).2
      intro hs
      have hp : (t,s) ∈ points n j := mem_points.mpr ⟨ht,hs⟩
      have hs' := (point_bounds hij hj hbad _ hp).2
      refine mem_filter.mpr ⟨mem_range.mpr hs',?_⟩
      rw [entry t s ht hs',ite_eq_left hs]
      exact (hpos _ hp).ne'
    have hcnt : (∑ t ∈ range 8, (w.get t).count) = 22 :=
      (sum_congr rfl fun t ht => cnt t (mem_range.mp ht)).trans hc
    change support w = 22
    simp only [sum_range_succ,sum_range_zero,Grid.get] at hcnt
    unfold support
    omega
  · intro t ht
    have ht' : t < 8 := by simp at ht; omega
    change 1 ≤ (w.get t).total
    rw [tot t ht']
    obtain ⟨s,hs⟩ := card_pos.mp (strong_one hij hj hbad hr ht')
    exact (hpos (t,s) (mem_points.mpr ⟨ht',hs⟩)).trans_le
      (single_le_sum (f:=fun s => μ (t,s)) (fun _ _ => Nat.zero_le _) hs)
  · change 2 * (w.r0.total+w.r1.total+w.r2.total+w.r5.total) + singles w ≤ 22
    omega

end Erdos699.Peaks.Eight.Quint.Nonic
