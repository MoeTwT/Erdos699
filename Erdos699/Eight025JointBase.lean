module

public import Erdos699.EightResidualSlots
public import Erdos699.Eight025Split

/-!
# Simultaneous restriction on the column index and the shared valuations

The two index factors stay separate in the size estimate. Multiply the
residual inequality by the powers removed at all four primes before
applying the upper bound on the ordinary levels. This preserves the
tradeoff between a small column and large shared divisors.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Residual
open Slots Nine Finset FlatThree.P87

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4500000

def sharedPower (n j p : ℕ) := p^shared n j (slot n p) p

def sharedWeight (n j : ℕ) := ∏ p ∈ indices 8, sharedPower n j p ^ m (slot n p)

def sharedMass (n j : ℕ) := ∏ p ∈ indices 8, sharedPower n j p

theorem shared_split {n : ℕ} (hn : 8 ≤ n) (j p : ℕ) :
    part n j p * sharedPower n j p = top n 8 p := by
  have ht := slot_lt n p
  have hd : shared n j (slot n p) p ≤ depth n 8 p := by
    apply Finset.sup_le
    intro u _
    have hnt : 0 < n-slot n p := by omega
    exact (Nat.factorization_le_factorization_of_dvd_right
      (Nat.gcd_dvd_left (n-slot n p) (j-u))
      (Nat.gcd_pos_of_pos_left _ hnt).ne' hnt.ne').trans
      (le_sup (f:=fun s => (n-s).factorization p) (mem_range.mpr ht))
  unfold part remainderPow sharedPower top
  rw [← pow_add,Nat.sub_add_cancel hd]

theorem joint_raw {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    n^357 * sharedWeight n j ≤
      2^5899 * (j*(n-j))^87 * ∏ p ∈ indices 8, top n 8 p ^ m (slot n p) := by
  obtain ⟨F,hF,hb,hv⟩ := split_witness hij hj (large hij hj hbad)
  have h := weighted (M:=444) (E:=357) hij hj (slot_lt n) (slot_dvd n) hbad
    (by decide +kernel) (by decide) hF hb hv
  apply (Nat.mul_le_mul_right (sharedWeight n j) h).trans
  have h1 : 840^444 * (2^1585 * (j*(n-j))^87) ≤ 2^5899 * (j*(n-j))^87 := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  rw [Nat.mul_assoc (840^444 * _), sharedWeight, ← prod_mul_distrib]
  apply Nat.mul_le_mul h1
  apply le_of_eq
  apply prod_congr rfl
  intro p _
  rw [← mul_pow, show remainderPow n j (slot n p) p * sharedPower n j p =
    top n 8 p from shared_split (by omega) j p]

theorem bound_peaks {n : ℕ} (hn : 1 < n) :
    (∏ p ∈ indices 8, top n 8 p ^ m (slot n p)) ^ 1000000 ≤
      n^(((Quad.pack (slot n)).map m).dot (levels n) + ((Quad.pack (slot n)).map m).sum) := by
  let f := fun p => m (slot n p)
  let U := fun p => low 9 1000000 n p + 1
  have hu : (∏ p ∈ indices 9, top n 8 p ^ f p)^1000000 ≤
      n^(∑ p ∈ indices 9, f p * U p) := by
    rw [← prod_pow, ← prod_pow_eq_pow_sum]
    apply prod_le_prod
    intro p hp
    rw [← pow_mul,Nat.mul_comm (f p),pow_mul,Nat.mul_comm (f p),pow_mul]
    apply Nat.pow_le_pow_left
    have hcomp : top n 8 p ≤ top n 9 p :=
      Nat.pow_le_pow_right (mem_filter.mp hp).2.pos (Finset.sup_le fun s hs =>
        le_sup (f:=fun t => (n-t).factorization p) (range_mono (by decide : 8 ≤ 9) hs))
    apply (Nat.pow_le_pow_left hcomp _).trans
    apply (Nat.le_pow_clog hn _).trans
    apply Nat.pow_le_pow_right (by omega)
    change levelAt 9 1000000 n p ≤ levelAt 9 1000000 n p - 1 + 1
    omega
  rw [Quad.pack_dot] at hu
  rw [show indices 8 = indices 9 by decide +kernel]
  apply hu.trans_eq
  congr 1
  simp only [Quad.pack,Quad.dot,Quad.map,Quad.sum,levels,U,f,Nat.mul_add,Nat.mul_one]
  omega

end Erdos699.Peaks.Eight.Residual
