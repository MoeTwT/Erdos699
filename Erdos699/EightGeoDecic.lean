module

public import Erdos699.EightGeoSeptic
public import Erdos699.EightGeoChecked
public import Erdos699.EightMultiGrid
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Excluding a prime decic on twenty-two strong marks -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open Finset MvPolynomial ShortSpan Multi Wide
open Solo (strongMarks strongCount strong_one strong_split)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

theorem points_sum (n j : ℕ) (μ : GridPt → ℕ) :
    (∑ p ∈ points n j, μ p) = ∑ t ∈ range 8, ∑ s ∈ strongMarks n j t, μ (t,s) := by
  rw [points,sum_image,sum_sigma]
  rintro ⟨t,s⟩ _ ⟨u,r⟩ _ h
  have h1 : t = u := congrArg Prod.fst h
  have h2 : s = r := congrArg Prod.snd h
  rw [h1,h2]

theorem no_ten {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hc : strongCount n j = 22) (hf : Prime F) (hd : F.totalDegree = 10)
    (hm : ∀ p ∈ points n j, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hfree : ∀ t ∈ ({3,4,6,7} : Finset ℕ), (∑ s ∈ strongMarks n j t, μ (t,s)) = 10)
    (hocc : 11 ≤ ∑ t ∈ ({0,1,2,5} : Finset ℕ), ∑ s ∈ strongMarks n j t, μ (t,s)) :
    False := by
  have he : (∑ p ∈ points n j, μ p) =
      40 + ∑ t ∈ ({0,1,2,5} : Finset ℕ), ∑ s ∈ strongMarks n j t, μ (t,s) := by
    rw [points_sum,show range 8 = ({3,4,6,7} : Finset ℕ) ∪ {0,1,2,5} by decide,
      sum_union (by decide)]
    congr 1
    exact (sum_congr rfl hfree).trans (by decide +kernel)
  have ht : 51 ≤ ∑ p ∈ points n j, μ p := by omega
  have hp := (points_card n j).trans hc
  obtain ⟨htot,hlo⟩ := ten hf hd hp hm ht
  have hhi := ten_upper hf hd hp hm ht
  have hocc' : (∑ t ∈ ({0,1,2,5} : Finset ℕ), ∑ s ∈ strongMarks n j t, μ (t,s)) = 11 := by
    rw [he] at htot
    exact Nat.add_left_cancel (show 40 + _ = 40 + 11 from htot)
  have mass (t : ℕ) (hb : t < 8) :
      2 * (strongMarks n j t).card ≤ ∑ s ∈ strongMarks n j t, μ (t,s) := by
    rw [Nat.mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun s hs => hlo (t,s) (mem_points.mpr ⟨hb,hs⟩)
  have hcnt : 17 ≤ ∑ t ∈ ({3,4,6,7} : Finset ℕ), (strongMarks n j t).card := by
    have hi := sum_le_sum (s:=({0,1,2,5} : Finset ℕ)) fun t ht =>
      mass t (by simp at ht; omega)
    rw [← mul_sum,hocc'] at hi
    rw [strong_split] at hc
    omega
  let g := Multi.marks n j μ
  let w := toGrid g
  have ht' (t : ℕ) (hb : t < 8) :
      (w.get t).total = ∑ s ∈ strongMarks n j t, μ (t,s) :=
    (toGrid_total g hb).trans (marks_sum hij hj hbad μ t hb)
  have count (t : ℕ) (hb : t < 8) : (w.get t).count = (strongMarks n j t).card := by
    rw [Row.count_eq]
    apply congrArg Finset.card
    ext s
    rw [mem_filter,mem_range]
    constructor
    · rintro ⟨hs,hne⟩
      rw [show w = toGrid g by rfl,toGrid_entry g hb hs] at hne
      exact of_not_not fun hm => hne (ite_eq_right hm)
    intro hs
    have hpt : (t,s) ∈ points n j := mem_points.mpr ⟨hb,hs⟩
    have hs' := (point_bounds hij hj hbad (t,s) hpt).2
    refine ⟨hs',?_⟩
    rw [show w = toGrid g by rfl,toGrid_entry g hb hs',show g t s = μ (t,s) from ite_eq_left hs]
    have hh := hlo (t,s) hpt
    omega
  have valid (t : ℕ) (hb : t < 8) : Valid t (w.get t) := by
    constructor
    · intro s hs
      rw [show w = toGrid g by rfl,toGrid_entry g hb hs]
      by_cases hx : s ∈ strongMarks n j t
      · have hpt : (t,s) ∈ points n j := mem_points.mpr ⟨hb,hx⟩
        rw [show g t s = μ (t,s) from ite_eq_left hx]
        have h₁ := hlo (t,s) hpt
        have h₂ := hhi (t,s) hpt
        omega
      exact Or.inl (ite_eq_right hx)
    intro s hs hts
    rw [show w = toGrid g by rfl,toGrid_entry g hb hs]
    exact ite_eq_right (fun hx => hts.not_ge (Quartic025.mark_le hij hj hbad hb (mem_filter.mp hx).1))
  have jets : w.Jets F := by
    intro t hb s hs e he'
    rw [show w = toGrid g by rfl,toGrid_entry g hb hs] at he'
    by_cases hx : s ∈ strongMarks n j t
    · rw [show g t s = μ (t,s) from ite_eq_left hx] at he'
      exact hm (t,s) (mem_points.mpr ⟨hb,hx⟩) e he'
    rw [show g t s = 0 from ite_eq_right hx] at he'
    omega
  have full : w.Full 10 := by
    intro t h
    exact (ht' t (by simp at h; omega)).trans (hfree t (by simpa using h))
  have pos (t : ℕ) (hb : t < 8) : 2 ≤ (w.get t).total := by
    rw [ht' t hb]
    exact (Nat.mul_le_mul_left 2 (strong_one hij hj hbad hr hb)).trans (mass t hb)
  have origin : 2 ≤ w.r0.a := by
    obtain ⟨s,hs⟩ := card_pos.mp (strong_one hij hj hbad hr (t:=0) (by decide))
    have hzero := Nat.eq_zero_of_le_zero (Quartic025.mark_le hij hj hbad (by decide : 0 < 8)
      (mem_filter.mp hs).1)
    subst s
    change 2 ≤ g 0 0
    rw [show g 0 0 = μ (0,0) from ite_eq_left hs]
    exact hlo (0,0) (mem_points.mpr ⟨by decide,hs⟩)
  refine reject (w:=w) checked valid full ?_
    ⟨origin,pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 5 (by decide)⟩ ?_
    (Grid.free_moments hf hd (by decide) jets full) (Grid.passes_true hf hd (by decide) jets full)
  · have h := hocc'
    simp [sum_insert] at h
    have a := ht' 0 (by decide)
    have b := ht' 1 (by decide)
    have c := ht' 2 (by decide)
    have d := ht' 5 (by decide)
    simp only [Grid.get] at a b c d
    omega
  have a := count 3 (by decide)
  have b := count 4 (by decide)
  have c := count 6 (by decide)
  have d := count 7 (by decide)
  simp only [Grid.get] at a b c d
  rw [a,b,c,d]
  simpa [sum_insert,add_assoc] using hcnt

end Erdos699.Peaks.Eight.Quint.Geo
