module

public import Erdos699.EightLiftWeight

/-! # Combining the local orders at every large prime

The interpolation factor is shared by all primes, even when two primes
have the same cell. The power of each prime is checked separately.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.LiftDigit
open Finset Slots Residual
set_option Elab.async false
set_option maxHeartbeats 2800000

def targetOrder (a b w : ℕ → ℕ) (t s : ℕ) :=
  a s + b (t-s) + w (tag t s) + bonus a b w t s

def paid (n j Z : ℕ) (a b w : ℕ → ℕ) : Prop :=
  ∀ p t : ℕ, p.Prime → 8 < p → t < 8 → top n 8 p ∣ n-t → 0 < depth n 8 p →
    let s := j % top n 8 p
    top n 8 p ^ targetOrder a b w t s ∣ frame n j a b w * Z

variable {n j Z G : ℕ} {a b w m : ℕ → ℕ} {jet : ℕ → ℕ → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include hij hj hbad

theorem funded_paid (hpay : funded n j Z a b w) : paid n j Z a b w := by
  intro p t hp hp8 ht hd he s
  obtain ⟨hn,hs,_⟩ := label_of_top hij hj hbad hp hp8 ht hd he
  change s ≤ t at hs
  have hx : top n 8 p ∣ j-s := Nat.dvd_sub_mod _
  have hy : top n 8 p ∣ n-j-(t-s) := by
    rw [show n-j-(t-s) = n-t-(j-s) by omega]
    exact Nat.dvd_sub hd hx
  have hz := base_line (central_gap hij hj hbad).le ht hn (rfl : j % top n 8 p = s)
  apply dvd_trans (cover_gain (a s) (b (t-s)) (w (tag t s)) hx hy hz (hpay p t hp hp8 ht hd he))
  apply Nat.mul_dvd_mul _ (dvd_refl _)
  apply Nat.mul_dvd_mul
  · apply Nat.mul_dvd_mul
    · exact dvd_prod_of_mem (fun i => (j-i) ^ a i) (mem_range.mpr (by omega : s < 8))
    exact dvd_prod_of_mem (fun i => (n-j-i) ^ b i) (mem_range.mpr (by omega : t-s < 8))
  exact dvd_prod_of_mem (fun l => line n j l ^ w l)
    (mem_range.mpr (show tag t s < 15 by unfold tag; omega))

theorem weighted_prime_bound
    (hsum : ∀ t ∈ range 8, ∀ s ∈ range (t+1), m t ≤ targetOrder a b w t s + jet t s)
    (hg : ∀ t s : ℕ, t < 8 → s ≤ t → Nat.gcd (n-t) (j-s) ^ jet t s ∣ G)
    (hpay : paid n j Z a b w) (hf : 0 < frame n j a b w * Z * G)
    (p t : ℕ) (hp : p.Prime) (hpi : 8 ≤ p) (ht : t < 8) (hd : top n 8 p ∣ n-t) :
    m t * depth n 8 p ≤ (frame n j a b w * Z * G).factorization p := by
  rcases Nat.eq_zero_or_pos (depth n 8 p) with he|he
  · simp only [he, Nat.mul_zero, Nat.zero_le]
  have hp8 : 8 < p := lt_of_le_of_ne hpi (by rintro rfl; exact (by decide : ¬Nat.Prime 8) hp)
  let s := j % top n 8 p
  have hs : s ≤ t := (label_of_top hij hj hbad hp hp8 ht hd he).2.1
  have hx : top n 8 p ∣ j-s := Nat.dvd_sub_mod _
  apply (hp.pow_dvd_iff_le_factorization hf.ne').mp
  rw [Nat.mul_comm, pow_mul]
  apply dvd_trans (pow_dvd_pow (top n 8 p)
    (hsum t (mem_range.mpr ht) s (mem_range.mpr (Nat.lt_succ_of_le hs))))
  rw [pow_add]
  exact Nat.mul_dvd_mul (hpay p t hp hp8 ht hd he)
    ((pow_dvd_pow_of_dvd (Nat.dvd_gcd hd hx) _).trans (hg t s ht hs))

end Erdos699.Peaks.Eight.LiftDigit
