module

public import Erdos699.EightLiftDirections
public import Erdos699.EightPascalCover
import all Erdos699.EightLiftPascal

/-! # Central remainders or a diagonal at the second digit

For a block d prime to p, the order of n-t is exactly e. Thus every
axis selected by a zero share of d keeps r powers after division by
the aligned factor. If d = 2 the only remaining case is the diagonal.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LiftDigit
open Aligned PascalBlock Finset

set_option Elab.async false
set_option maxHeartbeats 2000000

variable {n j x s t p d e r : ℕ}

theorem block_order (hp : p.Prime) (ht : t < n) (hr : 0 < r)
    (hd : n % p^(e+r) = d*p^e+t) (hunit : ¬p ∣ d) :
    (n-t).factorization p = e := by
  have hn : n-t ≡ d*p^e [MOD p^(e+r)] := by
    apply Nat.ModEq.add_right_cancel' t
    rw [Nat.sub_add_cancel ht.le,← hd]
    exact (Nat.mod_modEq _ _).symm
  have nz : n-t ≠ 0 := by omega
  apply Nat.le_antisymm
  · by_contra! h
    have hpow := (hp.pow_dvd_iff_le_factorization nz).mpr
      (show e+1 ≤ (n-t).factorization p from h)
    have h' := (hn.dvd_iff (pow_dvd_pow p (by omega : e+1 ≤ e+r))).mp hpow
    rw [pow_succ,Nat.mul_comm d] at h'
    exact hunit ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos e)).mp h')
  apply (hp.pow_dvd_iff_le_factorization nz).mp
  exact (hn.dvd_iff (pow_dvd_pow p (by omega : e ≤ e+r))).mpr (dvd_mul_left _ _)

theorem block_excess (hx : 8 < x) (hxn : x ≤ n) (hp : p.Prime) (hp8 : 8 < p)
    (ht : t < 8) (he : 0 < e) (hr : 0 < r) (hd : n % p^(e+r) = d*p^e+t)
    (hunit : ¬p ∣ d) (hs : s ≤ t) (hxs : p^(e+r) ∣ x-s) :
    p^r ∣ (x-s) / part n x s := by
  have heq := block_order hp (by omega : t < n) hr hd hunit
  have hn : p ∣ n-t := by
    apply (dvd_pow_self p he.ne').trans
    rw [← heq]
    exact Nat.ordProj_dvd _ _
  have hpart := part_order hx hxn ht hs hp hp8 hn (by
    rw [heq]
    exact (pow_dvd_pow p (by omega : e ≤ e+r)).trans hxs)
  have hpos : 0 < (x-s) / part n x s :=
    Nat.div_pos (Nat.le_of_dvd (by omega : 0 < x-s) (part_dvd n x s)) (part_pos (by omega))
  apply (hp.pow_dvd_iff_le_factorization hpos.ne').mpr
  have h := (hp.pow_dvd_iff_le_factorization (by omega : x-s ≠ 0)).mp hxs
  rw [Nat.factorization_div (part_dvd n x s),Finsupp.tsub_apply,hpart,heq]
  omega

theorem two_center (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p.Prime) (hp8 : 8 < p) (ht : t < 8) (he : 0 < e) (hr : 0 < r)
    (hd : n % p^(e+r) = 2*p^e+t) (hgap : 2*j+7 ≤ n)
    (hs : j % p^e < 4) (hu : t-j%p^e < 4) :
    p^r ∣ rest8 n j 4 ∨ p^(e+r) ∣ n-2*j+2*(j%p^e)-t := by
  have hunit : ¬p ∣ 2 := fun h => (show 2 < p by omega).not_ge (Nat.le_of_dvd (by decide) h)
  obtain ⟨s,rfl,hle,h⟩ := two_directions_gap hij hj hbad hp hp8 ht he hd hgap
  rcases h with h|h|h
  · have h' := block_excess hij (by omega) hp hp8 ht he hr hd hunit hle h
    left
    exact dvd_mul_of_dvd_left (h'.trans
      (dvd_prod_of_mem (fun a => (j-a)/part n j a) (mem_range.mpr hs))) _
  · have h' := block_excess (by omega : 8 < n-j) (Nat.sub_le _ _) hp hp8 ht he hr hd
      hunit (Nat.sub_le _ _) h
    left
    exact dvd_mul_of_dvd_right (h'.trans
      (dvd_prod_of_mem (fun a => (n-j-a)/part n (n-j) a) (mem_range.mpr hu))) _
  exact Or.inr h

end Erdos699.Peaks.Eight.LiftDigit
