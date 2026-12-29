module

public import Erdos699.EightConicRows
import all Erdos699.EightUnoccupied

/-!
# Prescribing the two labels of an unoccupied row
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Conic025
open Finset

set_option Elab.async false
set_option maxHeartbeats 2200000

theorem row_pay {n j t Z : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hf : t ∉ ({n % 8, n % 27, n % 125, n % 343} : Finset ℕ))
    (hZ : ∀ p ∈ largeRow n t, ∀ s : ℕ, s ≤ t → j % p = s →
      Nat.gcd (n-t) (j-s) ∣ Z) : n-t ∣ 420*Z := by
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
  have hm : p ∈ largeRow n t := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp,(dvd_pow_self p he).trans hd,by omega⟩,hp8⟩
  have hmod : j % p = j % p^k := by
    rw [← Nat.mod_mod_of_dvd j (dvd_pow_self p hk.ne'), Nat.mod_eq_of_lt (by omega : j % p^k < p)]
  exact dvd_mul_of_dvd_right ((Nat.dvd_gcd hd ((pow_dvd_pow p hek).trans
    (Nat.dvd_sub_mod j))).trans (hZ p hm _ hjt hmod)) _

theorem two_labels {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hf : t ∉ ({n % 8, n % 27, n % 125, n % 343} : Finset ℕ))
    (hc : (largeRow n t).card ≤ 2) :
    ∃ a b : ℕ, a < b ∧ b ≤ t ∧ (∃ p ∈ largeRow n t, j % p = a) ∧
      (∃ q ∈ largeRow n t, j % q = b) ∧
      ∀ Z : ℕ, Nat.gcd (n-t) (j-a) ∣ Z → Nat.gcd (n-t) (j-b) ∣ Z → n-t ∣ 420*Z := by
  obtain ⟨p,hp,htp,_⟩ := unoccupied_other hij hj hbad ht hf (Nat.zero_le _)
  obtain ⟨q,hq,htq,hne⟩ := unoccupied_other hij hj hbad ht hf htp
  have hpq : p ≠ q := by rintro rfl; exact hne rfl
  have hpair : ({p,q} : Finset ℕ) = largeRow n t := by
    apply eq_of_subset_of_card_le
    · intro r hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl <;> assumption
    simpa [hpq] using hc
  have hmod (r : ℕ) (hr : r ∈ largeRow n t) (hs : j % r^(n-t).factorization r ≤ t) :
      j % r = j % r^(n-t).factorization r := by
    obtain ⟨hr,hr8⟩ := mem_filter.mp hr
    obtain ⟨hpr,hd,hne⟩ := Nat.mem_primeFactors.mp hr
    have hk : 0 < (n-t).factorization r := (hpr.pow_dvd_iff_le_factorization hne).mp (by simpa using hd)
    rw [← Nat.mod_mod_of_dvd j (dvd_pow_self r hk.ne'),
      Nat.mod_eq_of_lt (by omega : j % r^(n-t).factorization r < r)]
  rw [← hmod p hp htp,← hmod q hq htq] at hne
  have hpay : ∀ Z, Nat.gcd (n-t) (j-j%p) ∣ Z → Nat.gcd (n-t) (j-j%q) ∣ Z → n-t ∣ 420*Z := by
    intro Z hpZ hqZ
    apply row_pay hij hj hbad ht hf
    rintro r hr _ _ rfl
    rw [← hpair,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl <;> assumption
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨_,_,h,(hmod p hp htp).trans_le htp,⟨q,hq,rfl⟩,⟨p,hp,rfl⟩,fun Z hqZ hpZ ↦
      hpay Z hpZ hqZ⟩
  exact ⟨_,_,h,(hmod q hq htq).trans_le htq,⟨p,hp,rfl⟩,⟨q,hq,rfl⟩,hpay⟩

theorem short_labels {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hf : t ∉ ({n % 8, n % 27, n % 125, n % 343} : Finset ℕ))
    (hc : (largeRow n t).card ≤ 2)
    (hl : ∀ p ∈ largeRow n t, j%p ≤ 5 ∧ (n-j)%p ≤ 5) :
    ∃ a b : ℕ, a<b ∧ b≤t ∧ b≤5 ∧ t≤5+a ∧ n-t∣420*(j-a)*(j-b) := by
  obtain ⟨a,b,hab,hb,⟨p,hp,ha⟩,⟨q,hq,hbq⟩,hpay⟩ := two_labels hij hj hbad ht hf hc
  have hbp := (hl q hq).1
  have hv := (hl p hp).2
  obtain ⟨hp,h8⟩ := mem_filter.mp hp
  have hn : n % p = t :=
    Eq.trans ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr (Nat.mem_primeFactors.mp hp).2.1).symm
      (Nat.mod_eq_of_lt (by omega))
  have hbj : n % p = ((n-j)%p + j%p)%p := by
    rw [← Nat.add_mod, Nat.sub_add_cancel (by omega : j ≤ n)]
  have : n % p ≤ (n-j)%p + j%p := hbj.trans_le (Nat.mod_le ..)
  refine ⟨a,b,hab,hb,by omega,by omega,?_⟩
  rw [Nat.mul_assoc]
  exact hpay _ (dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _)

end Erdos699.Peaks.Eight.Conic025
