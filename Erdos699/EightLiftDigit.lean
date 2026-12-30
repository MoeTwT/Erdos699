module

public import Erdos699.EightSoloPrimeAligned
public import Erdos699.EightExactRowProduct

/-! # The first nonzero digit above a row residue

If the base-p digits of n start with t, then zeros, a single 1
and r-1 more zeros, one of the two column residues stays small
through the whole block. This uses carry information strictly
above the power of p dividing n-t.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LiftDigit
open Aligned SoloPrime

set_option Elab.async false
set_option maxHeartbeats 2000000

variable {n j t p e r s x : ℕ}

private theorem residues_of_one (hp : p.Prime) (hp8 : 8 < p)
    (ht : t < 8) (he : 0 < e) (hr : 0 < r)
    (hd : n % p^(e+r) = p^e+t) :
    n % p^e = t ∧ n % p^(e+1) = p^e+t := by
  have hpe := hp8.trans_le (Nat.le_self_pow he.ne' p)
  constructor
  · rw [← Nat.mod_mod_of_dvd n (pow_dvd_pow p (by omega : e ≤ e+r)), hd,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : t < p^e)]
  have hlt : p^e+t < p^(e+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (p^e) hp.two_le
    omega
  rw [← Nat.mod_mod_of_dvd n (pow_dvd_pow p (by omega : e+1 ≤ e+r)), hd,
    Nat.mod_eq_of_lt hlt]

theorem one_side (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p.Prime) (hp8 : 8 < p) (ht : t < 8) (he : 0 < e) (hr : 0 < r)
    (hd : n % p^(e+r) = p^e+t) :
    ∃ x s : ℕ, (x = j ∨ x = n-j) ∧ s ≤ t ∧ p^(e+r) ∣ x-s := by
  have hn := (residues_of_one hp hp8 ht he hr hd).1
  have hpe := hp8.trans_le (Nat.le_self_pow he.ne' p)
  have hi : p ∣ n.choose 8 := E699B3.dvd_choose_of_digit hp (by omega) he
    (by rw [hn,Nat.mod_eq_of_lt hpe]; exact ht)
  have low (k : ℕ) (hk : 0 < k) : j % p^k ≤ n % p^k := by
    by_contra! h
    exact hbad ⟨p,hp,hp8.le,Nat.dvd_gcd hi
      (E699B3.dvd_choose_of_digit hp (by omega) hk h)⟩
  rcases lt_or_ge (j % p^(e+r)) (p^e) with h|h
  · have hs := low e he
    rw [hn, ← Nat.mod_mod_of_dvd j (pow_dvd_pow p (by omega : e ≤ e+r)),
      Nat.mod_eq_of_lt h] at hs
    exact ⟨j,_,Or.inl rfl,hs,Nat.dvd_sub_mod j⟩
  have hs := low (e+r) (by omega)
  rw [hd] at hs
  let u := p^e+t-j%p^(e+r)
  have hu : u ≤ t := by unfold u; omega
  have hc : j%p^(e+r)+u ≡ j+(n-j) [MOD p^(e+r)] := by
    rw [Nat.add_sub_of_le (by omega : j ≤ n), show j%p^(e+r)+u = n%p^(e+r) by
      unfold u; omega]
    exact Nat.mod_modEq _ _
  exact ⟨n-j,u,Or.inr rfl,hu,((Nat.mod_modEq _ _).add_left_cancel hc).dvd'⟩

/-- The excess r levels cannot already be present in the aligned divisor. -/
theorem excess (hx : 8 < x) (hxn : x ≤ n)
    (hp : p.Prime) (hp8 : 8 < p) (ht : t < 8) (he : 0 < e) (hr : 0 < r)
    (hd : n % p^(e+r) = p^e+t) (hs : s < 4) (hxs : p^(e+r) ∣ x-s) :
    p^r ∣ (x-s) / part n x s := by
  have ha : 0 < part n x s := part_pos (by omega)
  have hb : (part n x s).factorization p ≤ e := by
    by_contra! hh
    have hpow := (hp.pow_dvd_iff_le_factorization ha.ne').mpr
      (show e+1 ≤ (part n x s).factorization p from hh)
    obtain ⟨u,hu,hd'⟩ := choose_slot (by decide : 0 < 8) (by omega : 8 < n)
      hp (hpow.trans (part_to_eight hx hxn le_rfl hs))
    have hpe := hp8.trans_le (Nat.le_self_pow he.ne' p)
    have hpe' : 8 < p^(e+1) := hp8.trans_le (Nat.le_self_pow (Nat.succ_ne_zero e) p)
    have hn : n % p^(e+1) = u := Eq.trans
      ((Nat.modEq_iff_dvd' (by omega : u ≤ n)).mpr hd').symm (Nat.mod_eq_of_lt (by omega))
    have := (residues_of_one hp hp8 ht he hr hd).2
    omega
  have hq := Nat.mul_div_cancel' (part_dvd n x s)
  have hz : (x-s) / part n x s ≠ 0 := by
    intro h
    rw [h,Nat.mul_zero] at hq
    omega
  apply (hp.pow_dvd_iff_le_factorization hz).mpr
  have h := (hp.pow_dvd_iff_le_factorization (by omega : x-s ≠ 0)).mp hxs
  rw [← hq, Nat.factorization_mul ha.ne' hz, add_apply] at h
  omega

end Erdos699.Peaks.Eight.LiftDigit
