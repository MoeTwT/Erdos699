module

public import Erdos699.EightLiftBudget5102
public import Erdos699.EightLiftPascal
import all Erdos699.EightExactRowProduct

/-! # One bound for all selected children in the normalized Pascal block

Every large prime of the eighth binomial coefficient selects a row t
and a label a. Keep the orders of both children at that prime, weighted
by a and t-a. Their product is bounded independently of the support.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LiftDigit
open Aligned Finset SoloPrime PascalBlock FlatThree.P87

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 2000000000

def childWeight (n j p : ℕ) : ℕ :=
  let t := n % p
  let a := j % p
  (entry n 8 j (t+1) (a+1)).factorization p * axis a +
    (entry n 8 j (t+1) a).factorization p * axis (t-a)

def childProduct (n j : ℕ) : ℕ :=
  ∏ p ∈ (n.choose 8).primeFactors.filter (fun p => 8 ≤ p), p ^ childWeight n j p

private theorem cost_dvd (p n x : ℕ) {s : ℕ} (hs : s < 8) :
    p^(((x-s)/part n x s).factorization p * axis s) ∣ remainder n x := by
  rw [pow_mul]
  exact (pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _).trans
    (dvd_prod_of_mem (fun a => ((x-a)/part n x a)^axis a) (mem_range.mpr hs))

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))

include hij hj hbad

theorem pascal_dvd : childProduct n j ∣ both n j := by
  unfold childProduct
  apply RowProduct.combine
  · intro p hp q hq hne
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mpr hne).pow _ _
  intro p hp'
  obtain ⟨hp',hp8⟩ := mem_filter.mp hp'
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp'
  have hp9 : 8 < p := lt_of_le_of_ne hp8 (by rintro rfl; exact absurd hp (by decide))
  have ht : n % p < 8 := by
    obtain ⟨t,ht,hd'⟩ := choose_slot (by decide : 0 < 8) (by omega : 8 < n)
      hp (by simpa only [pow_one] using hd : p^1 ∣ n.choose 8)
    rw [pow_one] at hd'
    have hn : n % p = t := Eq.trans
      ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd').symm (Nat.mod_eq_of_lt (by omega))
    exact hn.trans_lt ht
  have ha : j % p ≤ n % p := by
    by_contra! h
    exact hbad ⟨p,hp,hp8,Nat.dvd_gcd hd (E699B3.dvd_choose_of_digit hp
      (by omega : j ≤ n) (by decide : 0 < 1) (by simpa only [pow_one] using h))⟩
  obtain ⟨h1,h2⟩ := children_orders hij hj hbad ht ha hp hp9
    (Nat.dvd_sub_mod n) (Nat.dvd_sub_mod j)
  simp only [childWeight,both,h1,h2,pow_add]
  exact Nat.mul_dvd_mul (cost_dvd p n j (ha.trans_lt ht))
    (cost_dvd p n (n-j) ((Nat.sub_le _ _).trans_lt ht))

theorem pascal_budget (hr : residues n 3 = ⟨5,1,0,2⟩) :
    childProduct n j ^ 1000000 < n^2750318 := by
  have hpos (x : ℕ) (hx : 8 < x) : 0 < remainder n x := by
    apply prod_pos
    intro s hs
    have := mem_range.mp hs
    exact pow_pos (Nat.div_pos (Nat.le_of_dvd (by omega : 0 < x-s) (part_dvd n x s))
      (part_pos (by omega))) _
  have hb : 0 < both n j := Nat.mul_pos (hpos _ hij) (hpos _ (by omega))
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd hb (pascal_dvd hij hj hbad)) _).trans_lt
    (residual_budget hij hj hbad hr)

end Erdos699.Peaks.Eight.LiftDigit
