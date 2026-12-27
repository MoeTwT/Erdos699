module

public import Erdos699.EightEarlyPositions
public import Erdos699.EightTwistGrid

/-!
# Two different large-prime residues at every unoccupied position

The small prime powers of n-t divide 420. If all its large prime powers
had the same residue s for j, then n-t would divide 420 times the gcd of
n-t and j-s. The bound at the grid point (t,s) excludes this.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Finset

set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

/-- Every prime power supported on a prime below eight divides 420
at an unoccupied position. -/
theorem unoccupied_small_power {n j t p e : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hf : t ∉ ({n % 8, n % 27, n % 125, n % 343} : Finset ℕ))
    (hp : p.Prime) (hp8 : p < 8) (hd : p^e ∣ n-t) : p^e ∣ 420 := by
  have hi : p ∈ indices 8 := mem_filter.mpr ⟨mem_range.mpr hp8,hp⟩
  obtain ⟨s,hs,hd'⟩ := locate (by decide : 1 ≤ 8) n p
  have hlo := Nat.pow_le_pow_left hp.two_le 3
  have hhi : p^3 ≤ 2^(100*threshold p) := by
    refine (Nat.pow_le_pow_left (show p ≤ 2^3 by omega) 3).trans ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rcases four_cases hi with rfl|rfl|rfl|rfl <;> decide
  have heq := stable_residue hij hj hbad hi hs hd' hlo hhi
  have hne : t ≠ s := by
    intro h
    apply hf
    rw [h,← heq]
    rcases four_cases hi with rfl|rfl|rfl|rfl <;> simp
  have hlt : p^e < 8 := by
    by_contra! hge
    have hd'' : p^e ∣ n-s :=
      (pow_dvd_pow p (((hp.pow_dvd_iff_le_factorization (by omega : n-t ≠ 0)).mp hd).trans
        (le_sup (f:=fun k => (n-k).factorization p) (mem_range.mpr ht)))).trans hd'
    have h₁ : n % p^e = t :=
      Eq.trans ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm
        (Nat.mod_eq_of_lt (ht.trans_le hge))
    have h₂ : n % p^e = s :=
      Eq.trans ((Nat.modEq_iff_dvd' (by omega : s ≤ n)).mpr hd'').symm
        (Nat.mod_eq_of_lt (hs.trans_le hge))
    exact hne (h₁.symm.trans h₂)
  exact (show ∀ m : ℕ, 0 < m → m < 8 → m ∣ 420 by
    intro m hm hm'
    interval_cases m <;> decide) _ (pow_pos hp.pos e) hlt

private theorem scale_gap {n g r k : ℕ} (hn : 0 < n)
    (hsize : 2^k ≤ n) (hr : r*1000000 ≤ k) (h : g^1000000 < n^769800)
    (hng : n ≤ 2^r*g) : False := by
  have hc : (2^r)^1000000 ≤ n^230200 := by
    rw [← pow_mul]
    exact ((Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans hsize).trans
      (Nat.le_self_pow (by decide) _)
  apply (lt_irrefl (n^1000000))
  calc
    _ ≤ (2^r*g)^1000000 := Nat.pow_le_pow_left hng _
    _ = (2^r)^1000000 * g^1000000 := mul_pow ..
    _ < n^230200 * n^769800 := (Nat.mul_le_mul_right _ hc).trans_lt
      (Nat.mul_lt_mul_of_pos_left h (pow_pos hn _))
    _ = _ := by rw [← pow_add]

private theorem unoccupied_gap {n j t s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hs : s ≤ t) : ¬ n-t ∣ 420 * Nat.gcd (n-t) (j-s) := by
  intro hd
  let g := Nat.gcd (n-t) (j-s)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hn : n ≤ 2^9 * g := by
    have h := Nat.le_of_dvd (by omega : 0 < 420 * g) hd
    omega
  exact scale_gap (by omega : 0 < n) (large hij hj hbad) (by decide : 9*1000000 ≤ 100000000)
    (slot_gcd_lt hij hj hbad ht hs) hn

/-- For each proposed common residue s there is a prime whose full
power in n-t gives another residue. -/
theorem unoccupied_other {n j t s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hf : t ∉ ({n % 8, n % 27, n % 125, n % 343} : Finset ℕ))
    (hs : s ≤ t) :
    ∃ p ∈ ((n-t).primeFactors.filter fun p => 8 ≤ p),
      j % p^(n-t).factorization p ≤ t ∧ j % p^(n-t).factorization p ≠ s := by
  by_contra h
  apply unoccupied_gap hij hj hbad ht hs
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hd
  rcases lt_or_ge p 8 with hp8|hp8
  · exact dvd_mul_of_dvd_left (unoccupied_small_power hij hj hbad ht hf hp hp8 hd) _
  by_cases he : e = 0
  · simp [he]
  let k := (n-t).factorization p
  have hek : e ≤ k := (hp.pow_dvd_iff_le_factorization (by omega : n-t ≠ 0)).mp hd
  have hk : 0 < k := (Nat.pos_of_ne_zero he).trans_le hek
  have hd' : p^k ∣ n-t := (hp.pow_dvd_iff_le_factorization (by omega : n-t ≠ 0)).mpr le_rfl
  have hp9 : 8 < p := lt_of_le_of_ne hp8 (by rintro rfl; exact absurd hp (by decide))
  have hq := hp9.trans_le (Nat.le_self_pow hk.ne' p)
  have hr : n % p^k = t :=
    Eq.trans ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd').symm
      (Nat.mod_eq_of_lt (ht.trans hq))
  have hjt : j % p^k ≤ t := by
    by_contra! hgt
    have hd8 : p ∣ n.choose 8 := E699B3.dvd_choose_of_digit hp (by omega) hk
      (by rw [hr,Nat.mod_eq_of_lt hq]; exact ht)
    exact hbad ⟨p,hp,hp8,Nat.dvd_gcd hd8
      (E699B3.dvd_choose_of_digit hp (by omega : j ≤ n) hk (hr.trans_lt hgt))⟩
  have heq : j % p^k = s := by
    by_contra hne
    exact h ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,(dvd_pow_self p he).trans hd,by omega⟩,hp8⟩,hjt,hne⟩
  apply dvd_mul_of_dvd_right
  refine Nat.dvd_gcd hd ((pow_dvd_pow p hek).trans ?_)
  rw [← heq]
  exact Nat.dvd_sub_mod j

theorem unoccupied_two {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hf : t ∉ ({n % 8, n % 27, n % 125, n % 343} : Finset ℕ)) :
    1 < ((n-t).primeFactors.filter fun p => 8 ≤ p).card := by
  obtain ⟨p,hp,htp,_⟩ := unoccupied_other hij hj hbad ht hf (Nat.zero_le _)
  obtain ⟨q,hq,_,hne⟩ := unoccupied_other hij hj hbad ht hf htp
  by_contra! h
  exact hne (by rw [Finset.card_le_one.mp h q hq p hp])

end Erdos699.Peaks.Eight
