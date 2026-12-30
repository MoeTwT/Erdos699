module

public import Erdos699.EightPascalTightBudget
import all Erdos699.EightPascalJointPeaks
import all Erdos699.EightPascalDigitBound

/-! # Fixed factors on the two sides of the central cut

Every block of four contributes 4!, and at least one of the first
three labels on the two sides is zero modulo five.  The remaining
weights contribute further powers independently of the shared mass.
-/

@[expose] public section
noncomputable section
namespace Erdos699.PascalBlock
open Finset Peaks Peaks.Slots Peaks.Eight Peaks.Eight.Residual
open Nine FlatThree.P87 LiftDigit
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1000000000

private theorem small_quotient {x n s p e : ℕ} (hx : 8 < x) (hxn : x ≤ n) (hs : s < 8)
    (hp : p.Prime) (hp8 : p < 8) (hd : p^e ∣ x-s) :
    p^e ∣ (x-s) / Aligned.part n x s := by
  have hc : p.Coprime (Aligned.part n x s) := hp.coprime_iff_not_dvd.mpr fun h =>
    hp8.not_ge (Aligned.large_only (by omega : s < x) hxn hp h)
  apply (hc.pow_left e).dvd_of_dvd_mul_left
  rw [Nat.mul_div_cancel' (Aligned.part_dvd n x s)]
  exact hd

private theorem four_factor {n x : ℕ} (hx : 8 < x) (hxn : x ≤ n) :
    24 ∣ axisRest n x 4 := by
  have hc : Nat.Coprime (Nat.factorial 4) (axisFront n x 4) := by
    apply Nat.coprime_of_dvd
    intro p hp hd hf
    obtain ⟨s,hs,hd'⟩ := (hp.prime.dvd_finsetProd_iff _).mp hf
    have := mem_range.mp hs
    have := Aligned.large_only (by omega : s < x) hxn hp hd'
    have := hp.dvd_factorial.mp hd
    omega
  apply hc.dvd_of_dvd_mul_left
  rw [axis_split]
  exact Nat.factorial_dvd_descFactorial _ _

private theorem first_three {n x p : ℕ} (hx : 8 < x) (hxn : x ≤ n)
    (hp : p.Prime) (hp8 : p < 8) (hs : x%p < 3) :
    p ∣ axisRest n x 4 ∧ p^8 ∣ spareAxis n x := by
  have h : p^1 ∣ x-x%p := by rw [pow_one]; exact Nat.dvd_sub_mod _
  have hq := small_quotient hx hxn (by omega : x%p < 8) hp hp8 h
  have hd := spare_axis hx hxn (by omega : x%p < 8) hp hp8 h
  rw [pow_one] at hq hd
  constructor
  · exact hq.trans (dvd_prod_of_mem (fun s => (x-s)/Aligned.part n x s)
      (mem_range.mpr (by omega : x%p < 4)))
  exact (pow_dvd_pow p ((by decide +kernel : ∀ a ∈ range 3, 8 ≤ axis a - 9)
    _ (mem_range.mpr hs))).trans hd

private theorem even_side {n x : ℕ} (hx : 8 < x) (hxn : x ≤ n) (he : x%2 = 0) :
    2^42 ∣ spareAxis n x := by
  by_cases h : 4 ∣ x
  · have hd := spare_axis hx hxn (by decide : 0 < 8) (by decide : Nat.Prime 2)
      (by decide) (show 2^2 ∣ x-0 from h)
    exact (show (2:ℕ)^42 ∣ (2^2)^(axis 0 - 9) by decide +kernel).trans hd
  have h0 := small_quotient hx hxn (by decide : 0 < 8) (by decide : Nat.Prime 2)
    (by decide) (show 2^1 ∣ x-0 by omega)
  have h2 := small_quotient hx hxn (by decide : 2 < 8) (by decide : Nat.Prime 2)
    (by decide) (show 2^2 ∣ x-2 by omega)
  have hd := Nat.mul_dvd_mul (pow_dvd_pow_of_dvd h0 26) (pow_dvd_pow_of_dvd h2 8)
  apply hd.trans
  unfold spareAxis
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ _
    (by decide +kernel : ({0,2} : Finset ℕ) ⊆ range 8))
  simp [axis]

private theorem odd_side {n x : ℕ} (hx : 8 < x) (hxn : x ≤ n) (he : x%2 = 1) :
    2^17 ∣ spareAxis n x :=
  spare_axis hx hxn (by decide : 1 < 8) (by decide : Nat.Prime 2)
    (by decide) (show 2^1 ∣ x-1 by omega)

private theorem lower_units {n x a d t : ℕ}
    (hu : n^6249735 * a^9000000 * d^1000000 < t^9000000)
    (hb : x^9 ≤ a^9 * d) :
    n^6249735 * x^9000000 < t^9000000 := by
  apply lt_of_le_of_lt _ hu
  rw [Nat.mul_assoc, show 9000000 = 9*1000000 by decide, pow_mul x, pow_mul a, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hr

private theorem first_five :
    5 ∣ rest8 n j 4 ∧ 5^8 ∣ spareAxis n j * spareAxis n (n-j) := by
  have h5 : n%125 = 0 := congrArg (fun q => q.c) hr
  have h : j%5 < 3 ∨ (n-j)%5 < 3 := by omega
  rcases h with h|h
  · have hh := first_three hij (by omega : j ≤ n) (by decide : Nat.Prime 5) (by decide) h
    exact ⟨dvd_mul_of_dvd_left hh.1 _, dvd_mul_of_dvd_left hh.2 _⟩
  have hh := first_three (by omega : 8 < n-j) (Nat.sub_le _ _) (by decide : Nat.Prime 5)
    (by decide) h
  exact ⟨dvd_mul_of_dvd_right hh.1 _, dvd_mul_of_dvd_right hh.2 _⟩

theorem base_center_dvd : 2880 ∣ rest8 n j 4 := by
  have h24 := Nat.mul_dvd_mul (four_factor hij (by omega : j ≤ n))
    (four_factor (by omega : 8 < n-j) (Nat.sub_le n j))
  exact (by decide : Nat.Coprime (24*24) 5).mul_dvd_of_dvd_of_dvd h24 (first_five hij hj hr).1

theorem base_spare_dvd : 2^59 * 3^16 * 5^8 ∣ spareAxis n j * spareAxis n (n-j) := by
  have h2 : n%8 = 5 := congrArg (fun q => q.a) hr
  have hjn : j ≤ n := by omega
  have hx : 8 < n-j := by omega
  have htwo : 2^59 ∣ spareAxis n j * spareAxis n (n-j) := by
    by_cases h : j%2 = 0
    · rw [show (2:ℕ)^59 = 2^42 * 2^17 by decide +kernel]
      exact Nat.mul_dvd_mul (even_side hij hjn h) (odd_side hx (Nat.sub_le n j) (by omega))
    rw [show (2:ℕ)^59 = 2^17 * 2^42 by decide +kernel]
    exact Nat.mul_dvd_mul (odd_side hij hjn (by omega)) (even_side hx (Nat.sub_le n j) (by omega))
  have hthree : 3^16 ∣ spareAxis n j * spareAxis n (n-j) := by
    rw [show (3:ℕ)^16 = 3^8 * 3^8 by decide +kernel]
    exact Nat.mul_dvd_mul (first_three hij hjn (by decide : Nat.Prime 3) (by decide)
      (Nat.mod_lt j (by decide))).2
      (first_three hx (Nat.sub_le n j) (by decide : Nat.Prime 3) (by decide)
        (Nat.mod_lt (n-j) (by decide))).2
  exact (by decide +kernel : Nat.Coprime (2^59 * 3^16) (5^8)).mul_dvd_of_dvd_of_dvd
    ((by decide +kernel : Nat.Coprime (2^59) (3^16)).mul_dvd_of_dvd_of_dvd htwo hthree)
    (first_five hij hj hr).2

include hbad

theorem base_digit_center : oddThird n * 2880 ∣ missingThird n * rest8 n j 4 := by
  have hc : Nat.Coprime (oddThird n) 2880 := by
    apply Nat.coprime_of_dvd
    intro p hp hd hf
    have := oddThird_large hr hp hd
    have := hp.dvd_factorial.mp (hf.trans (by decide +kernel : 2880 ∣ Nat.factorial 8))
    omega
  exact hc.mul_dvd_of_dvd_of_dvd (digit_cover hij hj hbad hr)
    (dvd_mul_of_dvd_right (base_center_dvd hij hj hr) _)

theorem base_mass_bound : n*1401 ≤ missingThird n * rest8 n j 4 := by
  have hc : 0 < rest8 n j 4 := Nat.pos_of_ne_zero fun h => by
    have := Nat.pos_of_dvd_of_pos (center_dvd n j) (joint_pos hij hj)
    simp [h] at this
  have h5 : n%125 = 0 := congrArg (fun q => q.c) hr
  have h2 : n%8 = 5 := congrArg (fun q => q.a) hr
  apply le_trans _ (Nat.le_of_dvd (Nat.mul_pos (missing_pos n) hc)
    (base_digit_center hij hj hbad hr))
  unfold oddThird
  omega

theorem base_missing :
    n^6249735 * (2^119)^9000000 < missingThird n ^ 9000000 := by
  have hu := tight_missing hij hj hbad hr (base_spare_dvd hij hj hr) (base_mass_bound hij hj hbad hr)
  exact lower_units (x:=2^119) (a:=1401) (d:=2^874 * (2^59 * 3^16 * 5^8)) hu (by decide +kernel)

omit hbad in
theorem base_digit_exclusion {c : ℕ} (hc : c^9000000 ≤ n^6249735)
    (hm : missingThird n ≤ 2^119 * c) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hf
  apply (base_missing hij hj hf hr).not_ge
  refine (Nat.pow_le_pow_left hm _).trans ?_
  rw [mul_pow, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ hc

end Erdos699.PascalBlock
