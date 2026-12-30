module

public import Erdos699.EightAdaptFactor
public import Erdos699.EightAdaptSeven
public import Erdos699.EightAdaptCount

/-! # A weighted row test for all layouts of 5102

The two thresholds measure the cost of having only one or two
primes in a selected cell. A qualifying prime in one cell cannot
also account for a missing prime in a different cell.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Adapt
open Finset Slots Residual Solo
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option exponentiation.threshold 1000000000

def thin (n j d : ℕ) :=
  (selected n j).filter fun z => (cellSet n j z.1 z.2).card ≤ d

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad

theorem thin_bound {d k : ℕ} (hd : d ≤ 2) (hk : k*d*37 ≤ 76715) :
    (thin n j d).card ≤ (pool n k).card := by
  apply le_trans _ (card_image_le (f:=label n j))
  apply card_le_card
  intro z hz
  obtain ⟨hm,hc⟩ := mem_filter.mp hz
  have hh := (mem_selected.mp hm).2.2.2
  exact power_of_few hij hj hbad hh (hc.trans hd)
    ((Nat.mul_le_mul_right 37 (Nat.mul_le_mul_left k hc)).trans hk)

theorem cell_pos {z : ℕ × ℕ} (hz : z ∈ selected n j) :
    0 < (cellSet n j z.1 z.2).card := by
  by_contra! hc
  obtain ⟨p,hp,_⟩ := pair_sparse hij hj hbad (k:=1) (mem_selected.mp hz).2.2.2
    (by omega) (by omega)
  exact hc.not_gt (card_pos.mpr ⟨p,hp⟩)

theorem paid :
    3 * (selected n j).card ≤
      (∑ z ∈ selected n j, (cellSet n j z.1 z.2).card) +
        (thin n j 1).card + (thin n j 2).card := by
  let c := fun z : ℕ × ℕ => (cellSet n j z.1 z.2).card
  have he (d : ℕ) : (thin n j d).card =
      ∑ z ∈ selected n j, if c z ≤ d then 1 else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one]
    rfl
  rw [he 1,he 2,← sum_add_distrib,← sum_add_distrib]
  have h : (∑ _z ∈ selected n j, (3:ℕ)) = 3 * (selected n j).card := by
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
  rw [← h]
  apply sum_le_sum
  intro z hz
  have hp := cell_pos hij hj hbad hz
  change 3 ≤ c z + (if c z ≤ 1 then 1 else 0) + (if c z ≤ 2 then 1 else 0)
  change 0 < c z at hp
  split_ifs <;> omega

theorem weighted :
    strongCount n j + 2 * (selected n j).card + 4 ≤
      (n.choose 8).primeFactors.card + (pool n 1036).card + (pool n 2073).card := by
  have h₁ := thin_bound hij hj hbad (d:=1) (k:=2073) (by decide) (by decide)
  have h₂ := thin_bound hij hj hbad (d:=2) (k:=1036) (by decide) (by decide)
  have h₃ := paid hij hj hbad
  have h₄ := count_bound hij hj hbad (selected n j)
  omega

include hr

theorem forty_five :
    45 ≤ (n.choose 8).primeFactors.card + (pool n 1036).card + (pool n 2073).card := by
  have h := weighted hij hj hbad
  have hs := seven hij hj hbad hr
  have hm := twenty_seven_strong_5102 hij hj hbad hr
  omega

theorem seven_powers (hc : (n.choose 8).primeFactors.card = 31) :
    7 ≤ (pool n 2073).card := by
  have h := count_bound hij hj hbad (selected n j)
  have hm := twenty_seven_strong_5102 hij hj hbad hr
  have he : thin n j 1 = selected n j := by
    apply filter_true_of_mem
    intro z hz
    by_contra! hx
    have hlt : (∑ _z ∈ selected n j, (1:ℕ)) <
        ∑ z ∈ selected n j, (cellSet n j z.1 z.2).card :=
      sum_lt_sum (fun _ hu => cell_pos hij hj hbad hu) ⟨z,hz,hx⟩
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one] at hlt
    omega
  have ht := thin_bound hij hj hbad (d:=1) (k:=2073) (by decide) (by decide)
  rw [he] at ht
  exact (seven hij hj hbad hr).trans ht

theorem forty_six (hempty : pool n 1036 = ∅) :
    46 ≤ (n.choose 8).primeFactors.card := by
  have hn : 0 < n := by omega
  have hs := seven hij hj hbad hr
  have hf : ∀ z ∈ selected n j, 3 ≤ (cellSet n j z.1 z.2).card := by
    intro z hz
    by_contra! hc
    have h := power_of_few hij hj hbad (k:=1036) (mem_selected.mp hz).2.2.2
      (by omega) (by omega)
    rw [hempty,image_empty] at h
    exact notMem_empty _ h
  obtain ⟨x,y,_,_,_,_,hh⟩ := Trio.triple_strong hij hj hbad hr
  have h4 : 4 ≤ (cellSet n j x y).card := by
    by_contra! hc
    obtain ⟨p,hp,hd,hq⟩ := Outer.trio_sparse hij hj hbad hh (by omega)
    have h := (mem_pool hp hd ((Nat.pow_le_pow_right hn
      (show 1036 ≤ 1633 by decide)).trans_lt hq)).1
    rw [hempty] at h
    exact notMem_empty _ h
  by_cases hz : (x,y) ∈ selected n j
  · exact count_inside hij hj hbad hr hs hf hz h4
  exact count_outside hij hj hbad hr hs hf hz (le_trans (by decide : 2 ≤ 4) h4)

omit hbad in
theorem row_exclusion
    (h : (n.choose 8).primeFactors.card + (pool n 1036).card + (pool n 2073).card < 45 ∨
        (pool n 1036 = ∅ ∧ (n.choose 8).primeFactors.card < 46)) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hf
  rcases h with hl|⟨he,hl⟩
  · exact hl.not_ge (forty_five hij hj hf hr)
  exact hl.not_ge (forty_six hij hj hf hr he)

end Erdos699.Peaks.Eight.Quint.Pencil.Adapt
