module

public import Erdos699.EightTwelveFactors

/-!
# An obstruction to smooth polynomial values on every row

At least one label in each row has a grid gcd containing a prime above
seven. Thus for every integer polynomial vanishing at (n,j), one of the
values in that row is either zero or has a prime divisor above seven.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset

set_option Elab.async false
set_option maxHeartbeats 1500000

theorem row_detect {n j r : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : r < 8) :
    ∃ s : ℕ, s ≤ r ∧ ∀ k : ℕ, ¬ Nat.gcd (n-r) (j-s) ∣ 210^k := by
  obtain ⟨p,hp,h8,hd⟩ := interval_prime hij hj hbad hr
  have hp8 : 8 < p := lt_of_le_of_ne h8 (by rintro rfl; exact absurd hp (by decide))
  have hm : n%p = r :=
    Eq.trans ((Nat.modEq_iff_dvd' (by omega : r ≤ n)).mpr hd).symm (Nat.mod_eq_of_lt (by omega))
  have hs : j%p ≤ r := by
    by_contra! h
    have hd8 : p ∣ n.choose 8 := E699B3.dvd_choose_of_digit (e:=1) hp (by omega) (by decide)
      (by rw [pow_one,hm,Nat.mod_eq_of_lt hp8]; exact hr)
    exact hbad ⟨p,hp,h8,Nat.dvd_gcd hd8 (E699B3.dvd_choose_of_digit (e:=1) hp
      (by omega) (by decide) (by rw [pow_one,hm]; exact h))⟩
  refine ⟨j%p,hs,?_⟩
  intro k hk
  have hdp := hp.dvd_of_dvd_pow ((Nat.dvd_gcd hd (Nat.dvd_sub_mod j)).trans hk)
  have hl : ∀ q ∈ Nat.primeFactors 210, q < 8 := by decide +kernel
  exact h8.not_gt (hl p (Nat.mem_primeFactors.mpr ⟨hp,hdp,by decide⟩))

end Erdos699.Peaks.Eight
