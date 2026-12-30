module

public import Erdos699.EightLiftDigit
public import Erdos699.EightPascalResidues

/-! # Exact orders on both children of a Pascal entry

At a prime belonging to (t,a), the parent is a unit. The two
children measure the orders left in the columns after the aligned
divisors have been removed. This holds for all eight rows.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LiftDigit
open Aligned SoloPrime PascalBlock Finset
set_option Elab.async false
set_option maxHeartbeats 2500000

variable {n j t a p x s : ℕ}

private theorem part_order (hx : 8 < x) (hxn : x ≤ n) (ht : t < 8) (hs : s ≤ t)
    (hp : p.Prime) (hp8 : 8 < p) (hd : p ∣ n-t)
    (hxs : p^((n-t).factorization p) ∣ x-s) :
    (part n x s).factorization p = (n-t).factorization p := by
  have hpart := (part_pos (n:=n) (by omega : s < x)).ne'
  have hn : n-t ≠ 0 := by omega
  have hd' := (hp.pow_dvd_iff_le_factorization hn).mpr (le_refl _)
  apply Nat.le_antisymm
  · set e := (part n x s).factorization p
    by_cases he : e = 0
    · omega
    have hpow : p^e ∣ part n x s := (hp.pow_dvd_iff_le_factorization hpart).mpr le_rfl
    have hf : p.Coprime (8-s).factorial :=
      hp.coprime_iff_not_dvd.mpr (by rw [hp.dvd_factorial]; omega)
    have ha : p^e ∣ (n-s).descFactorial (8-s) := hpow.trans (Nat.gcd_dvd_right _ _)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at ha
    obtain ⟨u,hu,hdn⟩ := choose_slot (by omega : 0 < 8-s) (by omega : 8-s < n-s)
      hp ((hf.pow_left e).dvd_of_dvd_mul_left ha)
    rw [Nat.sub_sub] at hdn
    have hn1 : n % p = s+u := Eq.trans
      ((Nat.modEq_iff_dvd' (by omega : s+u ≤ n)).mpr ((dvd_pow_self p he).trans hdn)).symm
        (Nat.mod_eq_of_lt (by omega))
    have hn2 : n % p = t := Eq.trans
      ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm (Nat.mod_eq_of_lt (by omega))
    rw [show s+u = t by omega] at hdn
    exact (hp.pow_dvd_iff_le_factorization hn).mp hdn
  apply (hp.pow_dvd_iff_le_factorization hpart).mp
  apply Nat.dvd_gcd
  · have hc : p.Coprime (Nat.gcd (x-s) (210^n)) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have h' := hp.dvd_of_dvd_pow (h.trans (Nat.gcd_dvd_right _ _))
      rw [show 210 = 2*3*5*7 by decide,hp.dvd_mul,hp.dvd_mul,hp.dvd_mul] at h'
      rcases h' with ((h|h)|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
    apply (hc.pow_left _).dvd_of_dvd_mul_right
    rw [stripped,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    exact hxs
  rw [Nat.descFactorial_eq_prod_range]
  apply dvd_trans _ (dvd_prod_of_mem (fun i => n-s-i) (mem_range.mpr (by omega : t-s < 8-s)))
  rw [Nat.sub_sub,Nat.add_sub_of_le hs]
  exact hd'

private theorem transfer {P C : ℕ} (hx : 8 < x) (hxn : x ≤ n) (ht : t < 8)
    (hs : s ≤ t) (hp : p.Prime) (hp8 : 8 < p) (hd : p ∣ n-t)
    (hP : 0 < P) (hC : 0 < C) (hu : ¬p ∣ P) (h : (n-t)*C = (x-s)*P) :
    C.factorization p = ((x-s) / part n x s).factorization p := by
  have hn : n-t ≠ 0 := by omega
  have hxs : x-s ≠ 0 := by omega
  have h1 := congrArg (fun z : ℕ => z.factorization p) h
  rw [Nat.factorization_mul hn hC.ne', Nat.factorization_mul hxs hP.ne', add_apply, add_apply,
    Nat.factorization_eq_zero_of_not_dvd hu] at h1
  have h2 := part_order hx hxn ht hs hp hp8 hd ((hp.pow_dvd_iff_le_factorization hxs).mpr
    (by omega))
  rw [Nat.factorization_div (part_dvd n x s), Finsupp.tsub_apply,h2]
  omega

theorem children_orders (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (ha : a ≤ t) (hp : p.Prime) (hp8 : 8 < p)
    (hd : p ∣ n-t) (hja : p ∣ j-a) :
    (entry n 8 j (t+1) (a+1)).factorization p =
      ((j-a) / part n j a).factorization p ∧
    (entry n 8 j (t+1) a).factorization p =
      ((n-j-(t-a)) / part n (n-j) (t-a)).factorization p := by
  have hseed : ¬p ∣ seed n 8 j := by
    intro h
    rcases hp.dvd_mul.mp (h.trans (seed_dvd n 8 j)) with hf|hg
    · exact hp8.not_ge (hp.dvd_factorial.mp hf)
    exact hbad ⟨p,hp,hp8.le,hg⟩
  have hu : ¬p ∣ entry n 8 j t a := fun h =>
    (row_exception hij.le hj hp (ht.trans hp8) ht hd hseed ha).mp h hja
  have hP := positive hij.le hj ht.le ha
  have hstep := step hij.le hj ht ha
  refine ⟨transfer hij (by omega) ht ha hp hp8 hd hP
    (positive hij.le hj ht (by omega : a+1 ≤ t+1)) hu hstep, ?_⟩
  apply transfer (by omega : 8 < n-j) (Nat.sub_le _ _) ht (Nat.sub_le _ _) hp hp8 hd hP
    (positive hij.le hj ht (by omega : a ≤ t+1)) hu
  apply Nat.add_right_cancel (m := (n-t) * entry n 8 j (t+1) (a+1))
  rw [← Nat.mul_add,← descend hij.le hj ht ha,hstep,← Nat.add_mul,
    show n-j-(t-a)+(j-a) = n-t by omega]

end Erdos699.Peaks.Eight.LiftDigit
