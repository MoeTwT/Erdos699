module

public import Erdos699.Eighth
public import Erdos699.OmaThirtyFive

/-!
# Exact column restrictions at an arbitrary prime-power position
-/

@[expose] public section
namespace Erdos699

open Finset

theorem choose_no_carry_at_residue {n p a r : ℕ} (hp : p.Prime)
    (h : n % p^a = r) : (n.choose r).factorization p = 0 := by
  have hr : r ≤ n := h ▸ Nat.mod_le n (p^a)
  rw [Nat.factorization_choose hp hr (Nat.lt_succ_self (Nat.log p n))]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hd
  have hd1 := (Finset.mem_Ico.mp hm).1
  have hq : 1 < p^d := one_lt_pow₀ hp.one_lt (by omega)
  have hsum := E699Whole.carry_residue hr hq hc
  have hc' : n % p^d < r % p^d := by
    have := Nat.mod_lt (n-r) (show 0 < p^d by omega)
    omega
  rcases le_total d a with hda|had
  · rw [← h, Nat.mod_mod_of_dvd _ (pow_dvd_pow p hda)] at hc'
    exact (Nat.lt_irrefl _ hc')
  · have ha : r ≤ n % p^d := by
      rw [← h, ← Nat.mod_mod_of_dvd n (pow_dvd_pow p had)]
      exact Nat.mod_le _ _
    exact hc'.not_ge ((Nat.mod_le _ _).trans ha)

theorem choose_column_position {n j p a r : ℕ} (hp : p.Prime)
    (h : n % p^a = r) (hr : r < j) (hj : j ≤ n) :
    p ^ (n.choose j * j.choose r * (j-r)).factorization p ≤ n-r := by
  have hsub : j-r ≤ n-r := by omega
  have hpos : 0 < j-r := by omega
  have hn := Nat.choose_ne_zero hsub
  have hb := (multiplied_position hpos hsub hp hn (dvd_refl _)).2
  rw [Nat.choose_mul hr.le, mul_assoc,
    Nat.factorization_mul (Nat.choose_ne_zero (hr.le.trans hj)) (Nat.mul_ne_zero hn hpos.ne'),
    add_apply, choose_no_carry_at_residue hp h, zero_add, mul_comm]
  exact hb

end Erdos699
