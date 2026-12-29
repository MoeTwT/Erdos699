module

public import Erdos699.EightThirteenOccupied
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A degree-thirteen equation in placement 5102 at twenty-three marks

The interpolation bounds leave only four free rows of length at least four, including two fours.
In this shape, a heavy occupied mark can be raised to order four. If
every occupied mark is lighter, three singleton rows can be used together.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyThree
open MvPolynomial Finset Solo ShortSpan

set_option Elab.async false
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}

theorem f_card (n j : ℕ) : (freeSet n j).card =
    (rowPoints n j 3).card + (rowPoints n j 4).card + (rowPoints n j 6).card +
      (rowPoints n j 7).card := by
  rw [freeSet,card_biUnion (free_rows_disjoint n j)]
  simp [frees,add_assoc]

private theorem long_row (h : (freeSet n j).card = 17) :
    ∃ t ∈ frees, 5 ≤ (rowPoints n j t).card := by
  by_contra! hn
  have h3 := hn 3 (by decide)
  have h4 := hn 4 (by decide)
  have h6 := hn 6 (by decide)
  have h7 := hn 7 (by decide)
  rw [f_card] at h
  omega

private theorem other_four (hf : (freeSet n j).card = 18)
    (h3 : (rowPoints n j 3).card = 4)
    (hl : ∀ t ∈ frees, 4 ≤ (rowPoints n j t).card) :
    ∃ t ∈ frees, t ≠ 3 ∧ (rowPoints n j t).card = 4 := by
  by_contra! hn
  have h4 := hn 4 (by decide) (by decide)
  have h6 := hn 6 (by decide) (by decide)
  have h7 := hn 7 (by decide) (by decide)
  have l4 := hl 4 (by decide)
  have l6 := hl 6 (by decide)
  have l7 := hl 7 (by decide)
  rw [f_card] at hf
  omega

variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

private theorem eighteen (c : Frame (score n j) (points n j) (freeSet n j) (occupiedPoints n j))
    (hf : (freeSet n j).card = 18) : False := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have ho : (occupiedPoints n j).card = 5 := by have := c.count;omega
  have hl (t) (ht : t ∈ frees) : 4 ≤ (rowPoints n j t).card := by
    by_contra! h
    apply c.short ho (part ht) (Nat.le_of_lt_succ h)
    have he := row_low hij hj hbad hp ht
    have ht' : t < 8 := by simp [frees] at ht;omega
    unfold massOf
    clear * - he ht'
    generalize (∑ p ∈ rowPoints n j t, score n j p) = m at he ⊢
    omega
  have h3 := le_antisymm (rowPoints_le hij hj hbad (by decide : 3 < 8)) (hl 3 (by decide))
  obtain ⟨t,ht,hne,hc⟩ := other_four hf h3 hl
  have hwt : 991990 ≤ massOf (score n j) (rowPoints n j t) := by
    have h := row_low hij hj hbad hp ht
    have ht' : t < 8 := by simp [frees] at ht;omega
    unfold massOf
    clear * - h ht' hc
    generalize (∑ p ∈ rowPoints n j t, score n j p) = m at h ⊢
    omega
  have hw3 : 999990 ≤ massOf (score n j) (rowPoints n j 3) := by
    have h := row_low hij hj hbad hp (by decide : 3 ∈ frees)
    unfold massOf
    clear * - h h3
    generalize (∑ p ∈ rowPoints n j 3, score n j p) = m at h ⊢
    omega
  let U := rowPoints n j 3 ∪ rowPoints n j t
  have hu : U ⊆ freeSet n j := union_subset (part (by decide)) (part ht)
  have huc : U.card = 8 := by
    unfold U
    rw [card_union_of_disjoint
      (row_disjoint hne.symm),hc,h3]
  have huw : 1991950 ≤ massOf (score n j) U := by
    unfold massOf U
    rw [sum_union (row_disjoint hne.symm)]
    clear * - hw3 hwt
    unfold massOf at *
    generalize (∑ p ∈ rowPoints n j t, score n j p) = mt at hwt ⊢
    generalize (∑ p ∈ rowPoints n j 3, score n j p) = m at hw3 ⊢
    omega
  have hlo : ∀ p ∈ occupiedPoints n j, score n j p < 291000 := by
    intro p hp
    by_contra! h
    obtain ⟨q,hq,hm⟩ := exists_max_image (rowPoints n j 3) (score n j) (card_pos.mp (by omega))
    refine c.prominent hu huc huw hp (part (by decide : 3 ∈ frees) hq) h ?_
    have he := sum_le_sum hm
    rw [sum_const,smul_eq_mul,h3] at he
    clear * - he hw3
    unfold massOf at *
    generalize (∑ p ∈ rowPoints n j 3, score n j p) = m at he hw3
    omega
  obtain ⟨V,hv,hvc,hvw⟩ := three_of_five hij hj hbad hr ho hlo
  exact c.remaining hf hu huc huw hv hvc hvw

/-- In placement 5102 a counterexample with 23 strong marks would yield
a nonzero integer equation of degree at most 13 and height at most 2^2700. -/
theorem root13 (hc : strongCount n j = 23) : Root13 n j := by
  by_contra hne
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have hs := (points_card n j).trans hc
  have ho := occupiedPoints_le hij hj hbad
  have hall := mass_log (by omega : 1 < n) (mass hij hj hbad hp hc)
  have hoc := mass_log (by omega : 1 < n) (occupiedPoints_weight hij hj hbad hp)
  have c : Frame (score n j) (points n j) (freeSet n j) (occupiedPoints n j) := by
    refine ⟨caps hij hj hbad hp hc hne,hs,free_rows_split _ _,free_rows_union _ _,?_,?_,
      free_low hij hj hbad hp⟩
    · unfold massOf
      clear * - hall hs
      omega
    unfold massOf
    clear * - hoc ho
    omega
  have hl : 14 ≤ (freeSet n j).card := by
    rw [freeSet,card_biUnion (free_rows_disjoint n j)]
    simp only [rowPoints_card]
    exact fourteen_free hij hj hbad hp
  have hocc : 4 ≤ (occupiedPoints n j).card := by
    have h := occupiedPoints_sum (fun _ => 1) n j
    simp only [sum_const,smul_eq_mul,mul_one] at h
    rw [h]
    exact (show 4 = ∑ _t ∈ ({0,1,2,5} : Finset ℕ), 1 by decide +kernel).trans_le
      (sum_le_sum fun t ht => strong_one hij hj hbad hp (by simp at ht; omega))
  have hcnt := c.count
  rcases (show (freeSet n j).card ≤ 16 ∨ (freeSet n j).card = 17 ∨
      (freeSet n j).card = 18 ∨ (occupiedPoints n j).card = 4 by omega) with h|h|h|h
  · exact c.few hl h
  · obtain ⟨t,ht,hk⟩ := long_row h
    obtain ⟨p,hp',hw⟩ := heavy_six hij hj hbad hr (by omega)
    have ht' : t < 8 := by simp [frees] at ht;omega
    exact c.seventeen h (part ht) hk (row_high hij hj hbad hp ht') hp' hw
  · exact eighteen hij hj hbad hr c h
  apply c.nineteen h (part (by decide : 3 ∈ frees)) (rowPoints_le hij hj hbad (by decide))
  have hw := row_low hij hj hbad hp (by decide : 3 ∈ frees)
  unfold massOf
  clear * - hw
  generalize (∑ p ∈ rowPoints n j 3, score n j p) = m at hw ⊢
  omega

end Erdos699.Peaks.Eight.Quint.TwentyThree
