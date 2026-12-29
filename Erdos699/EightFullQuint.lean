module

public import Erdos699.EightMoreCover
public import Erdos699.EightQuintUnique
import all Erdos699.EightQuintElim
import all Erdos699.EightGridSupport
import Mathlib.Data.Int.ModEq

/-!
# Quintic interpolation on a hypothetical twenty-one-point set

The full triangle of twenty-one coefficients is determined by the marks.
The input polynomial can have arbitrary height. Only the replacement
equation must have small coefficients.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open Finset MvPolynomial Solo ShortSpan

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

def points (n j : ℕ) : Finset (ℕ × ℕ) :=
  ((range 8).sigma (strongMarks n j)).image fun p => (p.1,p.2)

theorem mem_points {n j : ℕ} {p : ℕ × ℕ} :
    p ∈ points n j ↔ p.1 < 8 ∧ p.2 ∈ strongMarks n j p.1 := by
  constructor
  · intro hp
    obtain ⟨⟨t,s⟩,hm,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,hs⟩ := mem_sigma.mp hm
    exact ⟨mem_range.mp ht,hs⟩
  rintro ⟨ht,hs⟩
  exact mem_image.mpr ⟨⟨p.1,p.2⟩,mem_sigma.mpr ⟨mem_range.mpr ht,hs⟩,rfl⟩

theorem points_card (n j : ℕ) : (points n j).card = strongCount n j := by
  rw [points, card_image_of_injective,card_sigma]
  · rfl
  rintro ⟨t,s⟩ ⟨u,r⟩ h
  have h1 : t = u := congrArg Prod.fst h
  have h2 : s = r := congrArg Prod.snd h
  rw [h1,h2]

def powerRow (p : ℕ × ℕ) (d : Exp2) : ℤ := ∏ i, ![(p.1:ℤ),(p.2:ℤ)] i ^ d i

theorem evaluate_all {P : Biv} (hp : P.totalDegree ≤ 5) (p : ℕ × ℕ) :
    (∑ d ∈ indices 5, powerRow p d * P.coeff d) =
      eval ![(p.1:ℤ),(p.2:ℤ)] P := by
  rw [eval_eq']
  have h := sum_subset (f := fun d => P.coeff d * powerRow p d) (support_le hp)
    (fun d _ h => by rw [notMem_support_iff.mp h,zero_mul])
  exact (sum_congr rfl fun d _ => mul_comm (powerRow p d) (P.coeff d)).trans h.symm

theorem shrink_quintic (S : Finset (ℕ × ℕ)) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    {P : Biv} (hne : P ≠ 0) (hp : P.totalDegree ≤ 5)
    (hz : ∀ p ∈ S, eval ![(p.1:ℤ),(p.2:ℤ)] P = 0) :
    ∃ Q : Biv, Q ≠ 0 ∧ Small Q ∧ ∀ p ∈ S, eval ![(p.1:ℤ),(p.2:ℤ)] Q = 0 := by
  obtain ⟨d,hd⟩ := support_nonempty.mpr hne
  obtain ⟨T,ht,hcard,hspan⟩ := Quartic025.Box.select_fewer S (indices 5) powerRow
    P.coeff ⟨d,support_le hp hd,mem_support_iff.mp hd⟩
      (fun p h => (evaluate_all hp p).trans (hz p h))
  rw [indices_five] at hcard
  obtain ⟨Q,hq,sq,hz'⟩ := one_more T hcard (fun p h => hg p (ht h))
  refine ⟨Q,hq,sq,fun p h => ?_⟩
  rw [← evaluate_all sq.1]
  exact hspan Q.coeff (fun r hr => (evaluate_all sq.1 r).trans (hz' r hr)) p h

variable {n j : ℕ}
variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include hij hj hbad

theorem point_bounds (p : ℕ × ℕ) (hp : p ∈ points n j) : p.1 < 8 ∧ p.2 < 8 := by
  obtain ⟨ht,hs⟩ := mem_points.mp hp
  exact ⟨ht,(Quartic025.mark_le hij hj hbad ht (mem_filter.mp hs).1).trans_lt ht⟩

theorem covers_of_root {F : Biv} (hF : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hb : ∀ t : ℕ, t < 8 → ∀ s : ℕ, s ≤ t →
      (eval ![(t:ℤ),(s:ℤ)] F).natAbs ≤ 2^100000) : covers n j F := by
  intro t ht s hs
  have hst := Quartic025.mark_le hij hj hbad ht (mem_filter.mp hs).1
  have hdiv := grid_dvd F (by omega : t ≤ n) (by omega : s ≤ j)
  rw [hF,zero_sub,dvd_neg] at hdiv
  by_contra hne
  have hg := (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hdiv)).trans
    (hb t ht s hst)
  have hw := GridSupport.scale_bound (by decide : 0 < 2) hg (large hij hj hbad)
    (by decide : 100000*1000000 ≤ 100000000*1997)
  exact (mem_filter.mp hs).2.not_ge hw

variable (hr : Three.placement (residues n 3)) (hcount : strongCount n j ≤ 21)
include hr hcount

theorem quintic_interpolation {P : Biv} (hp : P.totalDegree ≤ 5) (hz : covers n j P) :
    P = 0 := by
  by_contra hne
  obtain ⟨F,hf,sf,hz'⟩ := shrink_quintic (points n j) (point_bounds hij hj hbad) hne hp
    (fun p hm => hz p.1 (mem_points.mp hm).1 p.2 (mem_points.mp hm).2)
  have hF : covers n j F := fun t ht s hs => hz' (t,s) (mem_points.mpr ⟨ht,hs⟩)
  have h0 := forced_zero hij hj hbad sf hF
  obtain ⟨A,ha,hd,heq⟩ := factor_large hf sf h0 (no_four hij hj hbad hr)
  obtain ⟨c,hc,hfc⟩ := scalar_multiple hf sf hd heq
  have root (p : Fin 2 → ℤ) (h : eval p F = 0) : eval p A = 0 := by
    rw [hfc,map_mul,eval_C] at h
    exact (mul_eq_zero.mp h).resolve_left hc
  refine no_cover_twenty_one hij hj hbad hr hcount ha heq ⟨heq.le,?_⟩ (root _ h0)
    (fun t ht s hs => root _ (hF t ht s hs))
  intro d
  have hb := sf.2 d
  rw [hfc,coeff_C_mul,Int.natAbs_mul] at hb
  exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hc)).trans hb

theorem no_short_quintic (P : Biv) (hp : P ≠ 0) (sp : Small P) :
    eval ![(n:ℤ),(j:ℤ)] P ≠ 0 := by
  intro h0
  apply hp
  apply quintic_interpolation hij hj hbad hr hcount sp.1
  apply covers_of_root hij hj hbad h0
  intro t ht s hs
  rw [← shiftAt_constant]
  have hb : ∀ i, (![(t:ℤ),(s:ℤ)] i).natAbs ≤ 7 := by
    intro i
    rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl|rfl <;> simp <;> omega
  exact (shift_coeff_le sp _ hb 0).trans (Nat.pow_le_pow_right (by decide) (by decide))

end Erdos699.Peaks.Eight.Quint
