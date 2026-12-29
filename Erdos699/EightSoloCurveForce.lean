module

public import Erdos699.Eight025FreeCurve
public import Erdos699.EightLineCoverSmall
import all Erdos699.EightLineCoverSmall
import all Erdos699.EightGridSupport
import Mathlib.Tactic.Ring

/-!
# Leaving one row out of a quartic interpolation

At each large mark outside the chosen row the full prime power divides
the quartic value. For primes in the chosen row use the factor n-w.
All other marks together cost at most 36 copies of the local height.
When the pure fourth power of Y is absent, the recovered roots on
each row number at most three by the small cubic obstruction.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset Slots ShortSpan PairMass Cubic025

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1500000

variable {n j w t : ℕ}

private theorem product_zero (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {Z : ℕ} (hb : Z ≤ 2^149*n^5)
    (hd : ∀ t : ℕ, t < 8 → ∀ s ∈ marks n j t,
      2^145 < Nat.gcd (n-t) (j-s) → Nat.gcd (n-t) (j-s) ∣ Z) : Z = 0 := by
  let G := fun t s => min (Nat.gcd (n-t) (j-s)) (2^145)
  let M := ∏ t ∈ range 8, ∏ s ∈ range (t+1), G t s
  have hM : M ≤ (2^145)^36 := by
    refine le_trans (prod_le_prod (s:=range 8) (f:=fun t => ∏ s ∈ range (t+1), G t s)
      fun t _ => prod_le_prod fun _ _ => min_le_right _ (2^145)) ?_
    simp only [prod_const, card_range]
    rw [prod_pow_eq_pow_sum]
    exact le_of_eq (congrArg (fun a : ℕ => (2^145)^a)
      (by decide +kernel : ∑ t ∈ range 8, (t+1) = 36))
  have hpos : 0 < M := by
    apply prod_pos
    intro u hu
    have hu' := mem_range.mp hu
    apply prod_pos
    intro s _
    exact lt_min (Nat.gcd_pos_of_pos_left _ (by omega)) (by decide)
  have div : (∏ p ∈ primes n, top n 8 p) ∣ M*Z := by
    apply LineCover.charge (Subset.refl _)
    intro p hp
    obtain ⟨ht,hs,hn,hy,_⟩ := point hij hj hbad hp
    have hg := Nat.dvd_gcd hn hy
    by_cases hl : 2^145 < Nat.gcd (n-n%p) (j-j%p)
    · have hm : j%p ∈ marks n j (n%p) := by
        obtain ⟨hpr,h8,_⟩ := PairMass.mem hp
        exact mem_image.mpr ⟨p,mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hpr,Nat.dvd_sub_mod n,by omega⟩,h8⟩,rfl⟩
      exact dvd_mul_of_dvd_right (hg.trans (hd _ ht _ hm hl)) _
    have hG : top n 8 p ∣ G (n%p) (j%p) := by
      rw [show G (n%p) (j%p) = _ from min_eq_left (le_of_not_gt hl)]
      exact hg
    exact dvd_mul_of_dvd_left ((hG.trans
      (dvd_prod_of_mem (G (n%p)) (mem_range.mpr (by omega)))).trans
      (dvd_prod_of_mem (fun t => ∏ s ∈ range (t+1), G t s) (mem_range.mpr ht))) _
  by_contra hne
  have hbudget : (M*2^149)^1000000 ≤ n^71910 := by
    apply GridSupport.scale_bound (b:=145*36+149) (by decide : 0 < 2) _
      (large hij hj hbad) (by decide)
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ hM
  apply (LineCover.high_with hij hj hbad hbudget).not_ge
  apply (Nat.le_of_dvd (Nat.mul_pos hpos (Nat.pos_of_ne_zero hne)) div).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left n (by decide : 0 < 16)) _)))

theorem Poly.force_away_large (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hw : w < 8) (hb : (P.val n j).natAbs ≤ 2^145*n^4)
    (hz : ∀ t : ℕ, t < 8 → t ≠ w → ∀ s ∈ marks n j t,
      2^145 < Nat.gcd (n-t) (j-s) → P.val t s = 0) : P.val n j = 0 := by
  have hu : (P.val n j).natAbs * (n-w) ≤ 2^149*n^5 := by
    rw [show 5 = 4+1 by decide,pow_succ n 4,← Nat.mul_assoc]
    exact Nat.mul_le_mul (hb.trans (Nat.mul_le_mul_right _ (by decide))) (Nat.sub_le _ _)
  have hh := product_zero hij hj hbad hu
  apply Int.natAbs_eq_zero.mp
  refine (mul_eq_zero.mp (hh ?_)).resolve_right (by omega)
  intro u hu' s hs hg
  by_cases he : u = w
  · subst u
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have hs' := mark_le hij hj hbad hu' hs
  have hd := P.grid_dvd (by omega : u ≤ n) (by omega : s ≤ j)
  rw [hz _ hu' he _ hs hg,sub_zero] at hd
  exact dvd_mul_of_dvd_left (Int.natAbs_dvd_natAbs.mpr hd) _

theorem Poly.force_away (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hw : w < 8) (hb : (P.val n j).natAbs ≤ 2^145*n^4)
    (hz : ∀ t : ℕ, t < 8 → t ≠ w → ∀ s ∈ marks n j t, P.val t s = 0) :
    P.val n j = 0 :=
  P.force_away_large hij hj hbad hw hb (fun t ht hu s hs _ => hz t ht hu s hs)

theorem Poly.three_roots (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t < 8)
    (hne : ∃ X Y : ℤ, P.val X Y ≠ 0) (hk : P.k = 0)
    (hl : ∀ x : ℕ, x < 12 → ∀ y : ℕ, y < 12 → (P.val x y).natAbs ≤ 2^145)
    (hp : P.val n j = 0) {S : Finset ℕ} (hz : ∀ s ∈ S, P.val t s = 0) : S.card ≤ 3 := by
  by_contra! h
  obtain ⟨Q,hq,heq⟩ := Poly.divide_row hne hk h hz
  have hsmall := Q.row_quotient_bound t (fun x hx y hy => by
    rw [← heq]
    exact hl x hx y (hy.trans (by decide)))
  rw [heq] at hp
  exact no_small_cubic hij hj hbad hr Q hq hsmall
    ((mul_eq_zero.mp hp).resolve_left (by clear * - hij hj ht; omega))

theorem Poly.three_large (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t < 8)
    (hne : ∃ X Y : ℤ, P.val X Y ≠ 0) (hk : P.k = 0)
    (hl : ∀ x : ℕ, x < 12 → ∀ y : ℕ, y < 12 → (P.val x y).natAbs ≤ 2^145)
    (hp : P.val n j = 0) :
    ((marks n j t).filter fun s => 2^145 < Nat.gcd (n-t) (j-s)).card ≤ 3 := by
  apply P.three_roots hij hj hbad hr ht hne hk hl hp
  intro s hs
  obtain ⟨hm,hg⟩ := mem_filter.mp hs
  exact P.large_grid hij hj hl hp t ht s (mark_le hij hj hbad ht hm) hg

end Erdos699.Peaks.Eight.Quartic025
