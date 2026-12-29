module

public import Erdos699.Eight025ConicForce
import Mathlib.Algebra.GCDMonoid.Basic

/-!
# Combining powers of grid gcds

Distinct points differ in at least one coordinate by a nonzero integer
of absolute value at most seven. Each pairwise overlap therefore divides
420. The bound below allows one factor of 420 per ordered pair.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open Finset

set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem overlap_prod {α : Type} (f : α → ℕ) (a : ℕ)
    {S : Finset α} (h : ∀ p ∈ S, Nat.gcd a (f p) ∣ 420) :
    Nat.gcd a (∏ p ∈ S, f p) ∣ 420^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp,card_insert_of_notMem hp,pow_succ']
    exact (gcd_mul_dvd_mul_gcd a (f p) _).trans (Nat.mul_dvd_mul
      (h p (mem_insert_self _ _)) (ih fun q hq => h q (mem_insert_of_mem hq)))

private theorem combine_powers {α : Type} {f : α → ℕ} {S : Finset α} {m k X : ℕ}
    (h : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nat.gcd (f p) (f q) ∣ 420)
    (hs : S.card ≤ m) (hd : ∀ p ∈ S, f p ^ k ∣ X) :
    (∏ p ∈ S, f p)^k ∣ (420^k)^(m*S.card) * X := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hsub := subset_insert p S
    have hcard := (card_le_card hsub).trans hs
    have hprod := ih (fun a ha b hb => h a (hsub ha) b (hsub hb)) hcard
      (fun a ha => hd a (hsub ha))
    have hg : Nat.gcd (f p ^ k) ((∏ q ∈ S, f q)^k) ∣ (420^k)^m := by
      rw [Nat.pow_gcd_pow, ← pow_mul, Nat.mul_comm k, pow_mul]
      apply pow_dvd_pow_of_dvd
      apply (overlap_prod f _ ?_).trans (pow_dvd_pow _ hcard)
      intro q hq
      exact h p (mem_insert_self _ _) q (hsub hq) (fun he => hp (he.symm ▸ hq))
    rw [prod_insert hp, mul_pow, card_insert_of_notMem hp, Nat.mul_succ,
      Nat.add_comm _ m, pow_add, Nat.mul_assoc]
    exact Conic025.combine (dvd_mul_of_dvd_right (hd p (mem_insert_self _ _)) _) hprod hg

theorem grid_overlap_pow {n j X k m : ℕ} {S : Finset (ℕ × ℕ)}
    (hn : 8 ≤ n) (hj : 8 ≤ j) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (hs : S.card ≤ m) (hd : ∀ p ∈ S, (Nat.gcd (n-p.1) (j-p.2))^k ∣ X) :
    (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2))^k ∣ 420^(k*(m*m)) * X := by
  have h (p : ℕ × ℕ) (hp : p ∈ S) (q : ℕ × ℕ) (hq : q ∈ S) (hne : p ≠ q) :
      Nat.gcd (Nat.gcd (n-p.1) (j-p.2)) (Nat.gcd (n-q.1) (j-q.2)) ∣ 420 := by
    by_cases hx : p.1 = q.1
    · exact Conic025.overlap hj (hg p hp).2 (hg q hq).2 (fun hy => hne (Prod.ext hx hy))
        (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    exact Conic025.overlap hn (hg p hp).1 (hg q hq).1 hx
      (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  rw [pow_mul]
  exact (combine_powers (f:=fun p => Nat.gcd (n-p.1) (j-p.2)) h hs hd).trans
    (Nat.mul_dvd_mul (pow_dvd_pow _ (Nat.mul_le_mul_left m hs)) (dvd_refl X))

theorem grid_overlap {n j X : ℕ} {S : Finset (ℕ × ℕ)}
    (hn : 8 ≤ n) (hj : 8 ≤ j) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (hs : S.card ≤ 12) (hd : ∀ p ∈ S, (Nat.gcd (n-p.1) (j-p.2))^46 ∣ X) :
    (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2))^46 ∣ 420^6624 * X := by
  rw [show 6624 = 46*(12*12) by decide]
  exact grid_overlap_pow hn hj hg hs hd

end Erdos699.Peaks.Eight.Quint
