module

public import Erdos699.EightSoloGridEscapeFree
import all Erdos699.EightLineCover
import all Erdos699.EightLineCoverSmall
import all Erdos699.EightGridSupport
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Fifteen strong marks away from any grid line

The determinant of the line supplies every prime power on that line.
All weak marks together cost less than the remaining exponent budget.
In the absence of a small quartic this leaves at least fifteen strong
points off the line, hence nineteen in total.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset Slots ShortSpan PairMass LineCover Quartic025

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}

theorem force_off_strong (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {l : Line} (hl : valid l) (hb : (P.val n j).natAbs ≤ 2^145*n^4)
    (hz : ∀ t : ℕ, t < 8 → ∀ s ∈ strongMarks n j t, ¬hit t s l → P.val t s = 0) :
    P.val n j = 0 := by
  have hline := value_bounds hij hj hbad hl
  have hdiv : (∏ p ∈ primes n, top n 8 p) ∣ strongLoss n j*((P.val n j).natAbs*value n j l) := by
    apply LineCover.charge (Subset.refl _)
    intro p hm
    obtain ⟨ht,hs,hn,hy,_⟩ := point hij hj hbad hm
    by_cases he : hit (n%p) (j%p) l
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hit_dvd hij hj hbad hm he) _) _
    have hg := Nat.dvd_gcd hn hy
    by_cases hl : (Nat.gcd (n-n%p) (j-j%p))^1000000 ≤ n^1997
    · exact dvd_mul_of_dvd_left (hg.trans (weak_dvd ht (by omega) hl)) _
    have hmk : j%p ∈ marks n j (n%p) := by
      obtain ⟨hpr,h8,_⟩ := PairMass.mem hm
      exact mem_image.mpr ⟨p,mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hpr,Nat.dvd_sub_mod n,by omega⟩,h8⟩,rfl⟩
    have hd := P.grid_dvd (by omega : n%p ≤ n) (by omega : j%p ≤ j)
    rw [hz _ ht _ (mem_filter.mpr ⟨hmk,lt_of_not_ge hl⟩) he,sub_zero] at hd
    exact dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (hg.trans (Int.natAbs_dvd_natAbs.mpr hd)) _) _
  have hbudget : (strongLoss n j*2^145)^1000000 ≤ n^71910 := by
    have hc := GridSupport.scale_bound (by decide : 0 < 2) (le_refl ((2:ℕ)^145))
      (large hij hj hbad) (by decide : 145*1000000 ≤ 100000000*2)
    rw [mul_pow]
    refine (Nat.mul_le_mul (strongLoss_le (by omega)) hc).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  by_contra hne
  have hpos : 0 < strongLoss n j*((P.val n j).natAbs*value n j l) :=
    Nat.mul_pos (strongLoss_pos (by omega)) (Nat.mul_pos (Int.natAbs_pos.mpr hne) hline.1)
  apply (high_with hij hj hbad hbudget).not_ge
  apply (Nat.le_of_dvd hpos hdiv).trans
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul hb hline.2).trans
  rw [Nat.mul_assoc, pow_succ (16*n) 4]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left n (by decide : 0 < 16)) _))

theorem fifteen_off_line_of_no_curve (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hnc : ∀ P : Poly, ¬SmallCurve P n j)
    {l : Line} (hl : valid l) :
    15 ≤ ∑ t ∈ range 8, ((strongMarks n j t).filter fun s => ¬hit t s l).card := by
  by_contra! h
  let A := fun t => (strongMarks n j t).filter fun s => ¬hit t s l
  let B := (range 8).sigma A
  let S := B.image fun p => (p.1,p.2)
  have hc : S.card ≤ 14 := by
    apply card_image_le.trans
    unfold B
    rw [card_sigma]
    exact Nat.le_of_lt_succ h
  have mem (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < 8 ∧ p.2 < 8 := by
    obtain ⟨⟨t,s⟩,hB,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,hs⟩ := mem_sigma.mp hB
    have ht8 := mem_range.mp ht
    have hmk : s ∈ marks n j t := (mem_filter.mp (mem_filter.mp hs).1).1
    exact ⟨ht8,(mark_le hij hj hbad ht8 hmk).trans_lt ht8⟩
  obtain ⟨P,hne,hz,hb,hgrid⟩ := Box.fourteen_points hc mem
  apply small_not_zero hij hj hbad hr hnc P hne hgrid
  apply force_off_strong P hij hj hbad hl (hb n j (by omega) (by omega))
  intro t ht s hs ho
  apply hz (t,s)
  exact mem_image.mpr ⟨⟨t,s⟩,mem_sigma.mpr
    ⟨mem_range.mpr ht,mem_filter.mpr ⟨hs,ho⟩⟩,rfl⟩

theorem line_bound_of_no_curve (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hnc : ∀ P : Poly, ¬SmallCurve P n j)
    {l : Line} (hl : valid l) :
    (∑ t ∈ range 8, ((strongMarks n j t).filter fun s => hit t s l).card) + 15 ≤
      strongCount n j := by
  apply (Nat.add_le_add_left (fifteen_off_line_of_no_curve hij hj hbad hr hnc hl) _).trans_eq
  rw [← sum_add_distrib]
  exact sum_congr rfl fun t _ =>
    card_filter_add_card_filter_not (s:=strongMarks n j t) (fun s => hit t s l)

theorem nineteen_of_no_curve (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hnc : ∀ P : Poly, ¬SmallCurve P n j) :
    19 ≤ strongCount n j := by
  obtain ⟨t,ht,h4⟩ := strong_four hij hj hbad hr
  have ht' : 1 ≤ t ∧ t < 8 := by simp at ht; omega
  let L : Line := ((t,0),(t,1))
  have hv : valid L := ⟨ht'.2,Nat.zero_le _,ht'.2,ht'.1,by simp [L]⟩
  have hsub : strongMarks n j t ⊆ (strongMarks n j t).filter fun s => hit t s L := by
    intro s hs
    exact mem_filter.mpr ⟨hs,by simp [hit,L,Nat.add_comm]⟩
  have ha := single_le_sum (s:=range 8)
    (f:=fun u => ((strongMarks n j u).filter fun s => hit u s L).card)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr ht'.2)
  have h4' := h4.trans ((card_le_card hsub).trans ha)
  exact (Nat.add_le_add_right h4' 15).trans (line_bound_of_no_curve hij hj hbad hr hnc hv)

end Erdos699.Peaks.Eight.Solo
