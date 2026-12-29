module

public import Erdos699.EightSepticLocal
public import Erdos699.EightPairMass
public import Erdos699.EightQuintFactorForce
import all Erdos699.EightLineCoverSmall
import all Erdos699.EightGridSupport
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Charging arbitrary orders of vanishing to powers of the grid gcds -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open Finset MvPolynomial Solo Slots PairMass LineCover

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}

/-- A jet condition is imposed at every strong mark, with no restriction on
the number of other zeros or on the number of primes at a single mark. -/
def jets (n j m : ℕ) (F : Biv) : Prop :=
  ∀ t : ℕ, t < 8 → ∀ s ∈ strongMarks n j t, ∀ d : Exp2, d 0 + d 1 < m →
    (shiftAt ![(t:ℤ),(s:ℤ)] F).coeff d = 0

theorem eval_dvd_jet {F : Biv} {t s m : ℕ} (ht : t ≤ n) (hs : s ≤ j)
    (h : ∀ d : Exp2, d 0 + d 1 < m → (shiftAt ![(t:ℤ),(s:ℤ)] F).coeff d = 0) :
    (Nat.gcd (n-t) (j-s))^m ∣ (eval ![(n:ℤ),(j:ℤ)] F).natAbs := by
  have hdiv := jet_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (n-t) (j-s)))
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (n-t) (j-s))) h
  have he : ![((n-t:ℕ):ℤ),((j-s:ℕ):ℤ)] + ![(t:ℤ),(s:ℤ)] = ![(n:ℤ),(j:ℤ)] := by
    funext i
    rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl|rfl <;> simp <;> omega
  rw [translate_eval,he] at hdiv
  simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv

theorem charge_power {M m : ℕ} {P : Finset ℕ} (hp : P ⊆ primes n)
    (hd : ∀ p ∈ P, (top n 8 p)^m ∣ M) : (∏ p ∈ P, top n 8 p)^m ∣ M := by
  rw [← prod_pow]
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p S hs ih =>
    have hp' := hp (mem_insert_self p S)
    have hsub := (subset_insert p S).trans hp
    have hc : ((top n 8 p)^m).Coprime (∏ q ∈ S, (top n 8 q)^m) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (((Nat.coprime_primes (PairMass.mem hp').1 (PairMass.mem (hsub hq)).1).mpr
        (by rintro rfl; contradiction)).pow _ _).pow _ _
    rw [prod_insert hs]
    exact hc.mul_dvd_of_dvd_of_dvd (hd p (mem_insert_self _ _))
      (ih hsub fun q hq => hd q (mem_insert_of_mem hq))

theorem jet_charge {m : ℕ} {F : Biv} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hz : jets n j m F) : (∏ p ∈ primes n, top n 8 p)^m ∣
      strongLoss n j ^ m * (eval ![(n:ℤ),(j:ℤ)] F).natAbs := by
  apply charge_power (Subset.refl _)
  intro p hm
  obtain ⟨ht,hs,hn,hy,_⟩ := point hij hj hbad hm
  have hg := Nat.dvd_gcd hn hy
  by_cases hl : (Nat.gcd (n-n%p) (j-j%p))^1000000 ≤ n^1997
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hg.trans (weak_dvd ht (by omega) hl)) m) _
  have hmk : j%p ∈ marks n j (n%p) := by
    obtain ⟨hpr,h8,_⟩ := PairMass.mem hm
    exact mem_image.mpr ⟨p,mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hpr,Nat.dvd_sub_mod n,by omega⟩,h8⟩,rfl⟩
  exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd hg m).trans
    (eval_dvd_jet (by omega) (by omega) (hz _ ht _ (mem_filter.mpr ⟨hmk,lt_of_not_ge hl⟩)))) _

/-- The small-prime budget allows a common coefficient loss per unit of
vanishing order. This form also applies to higher jets. -/
theorem jets_force {m : ℕ} {F : Biv} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hm : 0 < m) (hz : jets n j m F)
    (hb : (eval ![(n:ℤ),(j:ℤ)] F).natAbs ≤ (2^1800 * n^5)^m) :
    eval ![(n:ℤ),(j:ℤ)] F = 0 := by
  have hbudget : (strongLoss n j*2^1800)^1000000 ≤ n^71910 := by
    have hc := GridSupport.scale_bound (by decide : 0 < 2) (le_refl ((2:ℕ)^1800))
      (large hij hj hbad) (by decide : 1800*1000000 ≤ 100000000*18)
    rw [mul_pow]
    refine (Nat.mul_le_mul (strongLoss_le (by omega)) hc).trans ?_
    rw [← pow_add]
  by_contra hne
  have hpos := Nat.mul_pos (pow_pos (strongLoss_pos (n:=n) (j:=j) (by omega)) m)
    (Int.natAbs_pos.mpr hne)
  apply (Nat.pow_lt_pow_left (high_with hij hj hbad hbudget) hm.ne').not_ge
  apply (Nat.le_of_dvd hpos (jet_charge hij hj hbad hz)).trans
  rw [Nat.mul_assoc, mul_pow (strongLoss n j)]
  apply Nat.mul_le_mul_left
  exact hb.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left n (by decide)) 5)) m)

end Erdos699.Peaks.Eight.Quint
