module

public import Erdos699.EightStripped
public import Erdos699.EightRamp
import all Erdos699.EightRamp

/-!
# Shared large factors on an axis of the residue triangle

At label s only the row entries n-s through n-7 can supply a factor.
Remove the small prime powers from the shifted index before taking the gcd.
A power of 210 restores the full congruence certificate. It costs nothing
in the estimate at primes greater than seven.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Aligned
open Finset Slots

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

def part (n x s : ℕ) : ℕ :=
  Nat.gcd (stripped x s n) ((n-s).descFactorial (8-s))

theorem part_dvd (n x s : ℕ) : part n x s ∣ x-s :=
  (Nat.gcd_dvd_left _ _).trans (stripped_dvd _ _ _)

theorem part_pos {n x s : ℕ} (h : s < x) : 0 < part n x s :=
  Nat.gcd_pos_of_pos_left _ (stripped_pos h)

theorem large_only {n x s p : ℕ} (h : s < x) (hx : x ≤ n)
    (hp : p.Prime) (hd : p ∣ part n x s) : 8 ≤ p := by
  by_contra! h8
  have hh := (stripped_small h hp h8).mp (hd.trans (Nat.gcd_dvd_left _ _))
  have he := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hh
  have hl : n+1 ≤ p^(n+1) := (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)).le
  omega

def axisPart (n x : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∏ s ∈ range 8, part n x s ^ a s

theorem axis_pos {n x : ℕ} (h : 8 ≤ x) (a : ℕ → ℕ) : 0 < axisPart n x a :=
  prod_pos fun _ hs => pow_pos (part_pos ((mem_range.mp hs).trans_le h)) _

theorem axis_le {n x A : ℕ} {a : ℕ → ℕ} (h : 8 ≤ x) (ha : ∑ s ∈ range 8, a s = A) :
    axisPart n x a ≤ x^A := by
  rw [← ha, ← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro s hs
  have ht := mem_range.mp hs
  exact Nat.pow_le_pow_left ((Nat.le_of_dvd (by omega : 0 < x-s) (part_dvd n x s)).trans
    (Nat.sub_le _ _)) _

theorem axis_dvd {n x s t q A : ℕ} {a : ℕ → ℕ}
    (ha : ∑ u ∈ range 8, a u = A) (hst : s+t < 8)
    (hs : s ≡ x [MOD q]) (hn : s+t ≡ n [MOD q]) :
    q^a s ∣ axisPart n x a * (210^n)^A := by
  have hq : q ∣ stripped x s n * (210^n) := by
    have h := Nat.mul_dvd_mul (dvd_refl (stripped x s n)) (Nat.gcd_dvd_right (x-s) (210^n))
    rw [stripped, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at h
    exact hs.dvd'.trans h
  have hd : q ∣ (n-s).descFactorial (8-s) := by
    rw [Nat.descFactorial_eq_prod_range]
    apply dvd_trans _ (dvd_prod_of_mem (fun i => n-s-i) (mem_range.mpr (by omega : t < 8-s)))
    rw [Nat.sub_sub]
    exact hn.dvd'
  have hg : q ∣ part n x s * (210^n) := by
    rw [part, ← Nat.gcd_mul_right]
    exact Nat.dvd_gcd hq (dvd_mul_of_dvd_left hd _)
  have has : a s ≤ A := ha ▸ single_le_sum (f:=a) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (by omega : s < 8))
  refine (pow_dvd_pow_of_dvd hg _).trans ?_
  rw [mul_pow]
  exact mul_dvd_mul (dvd_prod_of_mem (fun i => part n x i ^ a i)
    (mem_range.mpr (by omega : s < 8))) (pow_dvd_pow _ has)

private theorem unpaid {n j F e : ℕ} {m : ℕ → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hF : 0 < F) (hv : Covers j (n-j) (F * 210^e) m) (p t : ℕ)
    (hp : p.Prime) (hpi : 8 ≤ p) (ht : t < 8) (hd : top n 8 p ∣ n-t) :
    m t * depth n 8 p ≤ F.factorization p := by
  have hnd : ¬p ∣ 210 := by
    intro h
    rw [show 210 = 2*3*5*7 by decide, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul] at h
    rcases h with ((h|h)|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  have h := prime_bound hij hj hbad (Nat.mul_pos hF (by positivity)) hv p t hp hpi ht hd
  rw [Nat.factorization_mul hF.ne' (by positivity), add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun h => hnd (hp.dvd_of_dvd_pow h)), add_zero] at h
  exact h

theorem weighted {n j F M D E C e : ℕ} {m pos : ℕ → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2) (ht : ∀ p, pos p < 8)
    (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hm : ∑ s ∈ range 8, m s = M) (hE : E+D = M)
    (hF : 0 < F) (hb : F ≤ C * n^D) (hv : Covers j (n-j) (F * 210^e) m) :
    n^E ≤ 840^M * C * ∏ p ∈ indices 8, top n 8 p ^ m (pos p) := by
  have h1 : n^M ≤ 2^M * block n m := by
    rw [← hm, block, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_le_prod
    intro s hs
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs; omega) _
  have hjets := unpaid hij hj hbad hF hv
  have h11 := hjets 11 (pos 11) (by decide) (by decide) (ht 11) (hd 11)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < n) D)
  calc
    _ = n^M := by rw [← pow_add, hE]
    _ ≤ 2^M * (F * toll 11 n M pos m) :=
      h1.trans (Nat.mul_le_mul_left _ (sizes (by omega) hm hF h11 hjets ht hd))
    _ ≤ 2^M * (C * n^D * toll 11 n M pos m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
    _ = _ := by
      rw [toll_eq, show (indices 8).filter (· ≠ 11) = indices 8 by decide +kernel,
        show (840 : ℕ) = 2*420 by decide, mul_pow]
      exact (show ∀ a b c d e : ℕ, a * (b*c*(d*e)) = a*d*b*e*c by intros; ring) _ _ _ _ _

end Erdos699.Peaks.Eight.Aligned
