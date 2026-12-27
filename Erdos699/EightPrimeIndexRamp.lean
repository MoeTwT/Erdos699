module

public import Erdos699.EightFirst
import all Erdos699.EightRamp

/-!
# An asymmetric ramp for large primes outside the first row factor

If the endpoint x has no large prime in common with n−1 through n−7,
then a residue pair (0,t) with 1 ≤ t ≤ 7 is impossible at large primes.
This permits removal of the factor x^5 from the usual product of
two descending ramps. The origin still gets the full fifth power of y.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.PrimeIndex
open Slots Finset Nine

set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000000

def weight (s : ℕ) := if s = 0 then 5 else 10-s

private def left (s : ℕ) := if s = 0 then 0 else 5-s
private def right (s : ℕ) := 5-s

private theorem contribution {n x p t : ℕ} (hn : 8 ≤ n) (hx : x ≤ n)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose x))
    (hmiss : ¬∃ q s : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ x ∧ 1 ≤ s ∧ s < 8 ∧ q ∣ n-s)
    (hF : 0 < block x left * block (n-x) right)
    (hp : p.Prime) (hpi : 8 ≤ p) (ht : t < 8) (hd : top n 8 p ∣ n-t) :
    weight t * depth n 8 p ≤ (block x left * block (n-x) right).factorization p := by
  let k := depth n 8 p
  change weight t * k ≤ _
  by_cases hzero : k = 0
  · simp [hzero]
  have hk := Nat.pos_of_ne_zero hzero
  have hp8 : 8 < p := lt_of_le_of_ne hpi (by rintro rfl; exact absurd hp (by decide))
  have hq : 8 < p^k := hp8.trans_le (Nat.le_self_pow hzero p)
  have hres : n % p^k = t :=
    Eq.trans ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm
      (Nat.mod_eq_of_lt (ht.trans hq))
  have hn8 : p ∣ n.choose 8 := E699B3.dvd_choose_of_digit hp hn hk
    (by rw [hres,Nat.mod_eq_of_lt hq]; exact ht)
  let u := x % p^k
  have hu : u ≤ t := by
    by_contra! h
    exact hbad ⟨p,hp,hpi,Nat.dvd_gcd hn8
      (E699B3.dvd_choose_of_digit hp hx hk (hres.trans_lt h))⟩
  have hu0 (h : u = 0) : t = 0 := by
    by_contra ht0
    have hpow := dvd_pow_self p hzero
    exact hmiss ⟨p,t,hp,hpi,hpow.trans (Nat.dvd_of_mod_eq_zero h),by omega,ht,hpow.trans hd⟩
  have hwt : weight t ≤ left u + right (t-u) := by
    unfold weight left right
    split_ifs <;> omega
  have hxu : u ≡ x [MOD p^k] := Nat.mod_modEq _ _
  have hyv : t-u ≡ n-x [MOD p^k] := by
    apply Nat.ModEq.add_left_cancel hxu
    rw [Nat.add_sub_of_le hu, Nat.add_sub_of_le hx]
    exact (Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd
  apply (hp.pow_dvd_iff_le_factorization hF.ne').mp
  rw [Nat.mul_comm, pow_mul]
  apply dvd_trans (pow_dvd_pow (p^k) hwt)
  rw [pow_add]
  exact mul_dvd_mul (block_dvd (hu.trans_lt ht) hxu left)
    (block_dvd ((Nat.sub_le _ _).trans_lt ht) hyv right)

theorem ramp {n j x : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hx : x = j ∨ x = n-j)
    (hmiss : ¬∃ p s : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ x ∧ 1 ≤ s ∧ s < 8 ∧ p ∣ n-s)
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    let w := (Quad.pack pos).map weight
    22000000 ≤ w.dot (levels n) + w.sum + 4 := by
  have he : n.choose x = n.choose j := by
    rcases hx with rfl|rfl
    · rfl
    · exact Nat.choose_symm (by omega)
  have hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose x) := by
    rwa [he]
  let F := block x left * block (n-x) right
  have hF : 0 < F := Nat.mul_pos (block_pos (by omega) _) (block_pos (by omega) _)
  have hb : F ≤ n^25 := by
    have h1 := block_upper (m:=left) (by omega : x ≤ n)
      (by decide +kernel : ∑ s ∈ range 8, left s = 10)
    have h2 := block_upper (m:=right) (Nat.sub_le n x)
      (by decide +kernel : ∑ s ∈ range 8, right s = 15)
    exact (Nat.mul_le_mul h1 h2).trans_eq (pow_add n 10 15).symm
  have hm : ∑ s ∈ range 8, weight s = 47 := by decide +kernel
  have hv (p t : ℕ) := @contribution n x p t (by omega) (by omega) hbad' hmiss hF
  have hl := sizes (b:=11) (m:=weight) (by omega) hm hF
    (hv 11 (pos 11) (by decide) (by decide) (ht 11) (hd 11)) hv ht hd
  rw [toll_eq, show (indices 8).filter (· ≠ 11) = indices 9 by decide +kernel] at hl
  have hn : n^47 ≤ 2^47 * block n weight := by
    rw [← hm, block, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_le_prod
    intro s hs
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs; omega) _
  apply weight_lower (D:=22) (B:=470) (pos:=pos) (m:=weight) (large hij hj hbad) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < n) 25)
  have hu : (∏ p ∈ indices 9, top n 8 p ^ weight (pos p)) ≤
      ∏ p ∈ indices 9, top n 9 p ^ weight (pos p) := by
    apply prod_le_prod
    intro p hp
    apply Nat.pow_le_pow_left
    apply Nat.pow_le_pow_right (mem_filter.mp hp).2.pos
    exact Finset.sup_le (fun s hs => le_sup (f:=fun t => (n-t).factorization p)
      (range_mono (by decide : 8 ≤ 9) hs))
  calc
    _ = n^47 := (pow_add n 22 25).symm
    _ ≤ 2^47 * (F * (420^47 * ∏ p ∈ indices 9, top n 8 p ^ weight (pos p))) :=
      hn.trans (Nat.mul_le_mul_left _ hl)
    _ ≤ 2^47 * (n^25 * (420^47 * ∏ p ∈ indices 9, top n 9 p ^ weight (pos p))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hb (Nat.mul_le_mul_left _ hu))
    _ = (2^47 * 420^47) * (∏ p ∈ indices 9, top n 9 p ^ weight (pos p)) * n^25 := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide +kernel))

end Erdos699.Peaks.Eight.PrimeIndex
