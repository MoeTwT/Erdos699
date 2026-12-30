module

public import Erdos699.EightLiftAll5102
public import Erdos699.Eight025JointBase
import all Erdos699.EightExactRowProduct

/-! # Charging the same bound for all Pascal children and all four peaks

Small primes are absent from the aligned divisors, so their shared
orders can be kept simultaneously with the selected large-prime orders.
In 5102 the respective small-prime weights are 26, 61, 70 and 52.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.LiftDigit
open Aligned Finset Slots Nine FlatThree.P87
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 2000000000

def pairedAxis (t : ℕ) : ℕ := [70,61,52,43,34,26,17,9].getD t 0

private theorem paired_le {t a : ℕ} (ht : t < 8) (ha : a ≤ t) :
    pairedAxis t ≤ axis a + axis (t-a) := by
  have h : ∀ k ∈ range 8, ∀ u ∈ range (k+1), pairedAxis k ≤ axis u + axis (k-u) := by
    decide +kernel
  exact h t (mem_range.mpr ht) a (mem_range.mpr (Nat.lt_succ_of_le ha))

def smallProduct (n j : ℕ) : ℕ :=
  ∏ p ∈ indices 8, Residual.sharedPower n j p ^ pairedAxis (Residual.slot n p)

private theorem small_axis {x n s p e : ℕ} (hx : 8 < x) (hxn : x ≤ n) (hs : s < 8)
    (hp : p.Prime) (hp8 : p < 8) (hd : p^e ∣ x-s) :
    (p^e)^axis s ∣ remainder n x := by
  have hc : p.Coprime (part n x s) := hp.coprime_iff_not_dvd.mpr fun h =>
    hp8.not_ge (large_only (by omega : s < x) hxn hp h)
  have hq : p^e ∣ (x-s)/part n x s := by
    apply (hc.pow_left e).dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' (part_dvd n x s)]
    exact hd
  exact (pow_dvd_pow_of_dvd hq _).trans
    (dvd_prod_of_mem (fun a => ((x-a)/part n x a)^axis a) (mem_range.mpr hs))

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

include hij hj in
theorem small_dvd : smallProduct n j ∣ both n j := by
  unfold smallProduct
  apply RowProduct.combine
  · intro p hp q hq hne
    unfold Residual.sharedPower
    exact (((Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hne).pow _ _).pow _ _
  intro p hp
  obtain ⟨hp8,hp⟩ := mem_filter.mp hp
  have hp8' := mem_range.mp hp8
  let t := Residual.slot n p
  have ht : t < 8 := Residual.slot_lt n p
  obtain ⟨a,ha,he⟩ := exists_mem_eq_sup (range (t+1)) (by simp)
    (fun u => (Nat.gcd (n-t) (j-u)).factorization p)
  have ha' := Nat.le_of_lt_succ (mem_range.mp ha)
  have hd : Residual.sharedPower n j p ∣ Nat.gcd (n-t) (j-a) := by
    change p^((range (t+1)).sup fun u => (Nat.gcd (n-t) (j-u)).factorization p) ∣ _
    rw [he]
    exact Nat.ordProj_dvd _ _
  have hl := hd.trans (Nat.gcd_dvd_right _ _)
  have hb := Nat.dvd_sub (hd.trans (Nat.gcd_dvd_left _ _)) hl
  rw [show n-t-(j-a) = n-j-(t-a) by omega] at hb
  apply (pow_dvd_pow (Residual.sharedPower n j p) (paired_le ht ha')).trans
  rw [pow_add]
  unfold Residual.sharedPower at hl hb ⊢
  exact Nat.mul_dvd_mul (small_axis hij (by omega) (ha'.trans_lt ht) hp hp8' hl)
    (small_axis (by omega : 8 < n-j) (Nat.sub_le _ _) ((Nat.sub_le t a).trans_lt ht) hp hp8' hb)

include hij hj hbad hr

theorem peak_weights :
    (Quad.pack (Residual.slot n)).map pairedAxis = ⟨26,61,70,52⟩ := by
  rw [Residual.slot_pack hij hj hbad,hr]
  decide +kernel

omit hr in
theorem combined_dvd : childProduct n j * smallProduct n j ∣ both n j := by
  have hc : (childProduct n j).Coprime (smallProduct n j) := by
    unfold childProduct smallProduct
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨hp,hp8⟩ := mem_filter.mp hp
    obtain ⟨hq8,hq⟩ := mem_filter.mp hq
    have := mem_range.mp hq8
    have h := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) hq).mpr
      (by omega : p ≠ q)
    unfold Residual.sharedPower
    exact ((h.pow_left _).pow_right _).pow_right _
  exact hc.mul_dvd_of_dvd_of_dvd (pascal_dvd hij hj hbad) (small_dvd hij hj)

omit hbad hr in
private theorem both_positive : 0 < both n j := by
  have hpos (x : ℕ) (hx : 8 < x) : 0 < remainder n x := by
    apply prod_pos
    intro s hs
    have := mem_range.mp hs
    exact pow_pos (Nat.div_pos (Nat.le_of_dvd (by omega : 0 < x-s) (part_dvd n x s))
      (part_pos (by omega))) _
  exact Nat.mul_pos (hpos _ hij) (hpos _ (by omega))

omit hij hj hbad hr in
private theorem side_bound (n x : ℕ) :
    axisPart n x axis * remainder n x ≤ x^87 := by
  have hs : ∑ s ∈ range 8, axis s = 87 := by decide +kernel
  rw [axisPart,remainder,← prod_mul_distrib,← hs,← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro s _
  rw [← mul_pow,Nat.mul_div_cancel' (part_dvd n x s)]
  exact Nat.pow_le_pow_left (Nat.sub_le _ _) _

theorem combined_columns :
    n^171249682 * (childProduct n j * smallProduct n j)^1000000 <
      (j*(n-j))^87000000 := by
  have hh := Nat.mul_le_mul (side_bound n j) (side_bound n (n-j))
  rw [Nat.mul_mul_mul_comm, ← mul_pow] at hh
  change pairedPart n j axis * both n j ≤ (j*(n-j))^87 at hh
  have hb := both_positive hij hj
  have hu := Nat.le_of_dvd hb (combined_dvd hij hj hbad)
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 1000000)).trans_lt ?_
  refine (Nat.mul_lt_mul_of_pos_right (aligned_high hij hj hbad hr) (pow_pos hb _)).trans_le ?_
  rw [← mul_pow, show 87000000 = 87*1000000 by decide, pow_mul]
  exact Nat.pow_le_pow_left hh _

theorem combined_budget :
    (childProduct n j * smallProduct n j)^1000000 < n^2750318 := by
  have hu := Nat.le_of_dvd (both_positive hij hj) (combined_dvd hij hj hbad)
  exact (Nat.pow_le_pow_left hu _).trans_lt (residual_budget hij hj hbad hr)

end Erdos699.Peaks.Eight.LiftDigit
