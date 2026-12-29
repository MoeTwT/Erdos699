module

public import Erdos699.EightSoloPrimeStrongDefs
public import Erdos699.EightSoloCurveResidual
public import Erdos699.EightSoloFour
import all Erdos699.EightLineCoverSmall
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Fourteen points of positive relative weight off every line

The budget outside a line and thirteen arbitrary points exceeds 71908
millionths. At all weak points together it is at most 71892 millionths,
so at least one remaining point is strong. This argument counts each
point once even when several primes give the same digit pair.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset Slots ShortSpan PairMass LineCover Quartic025

set_option Elab.async false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}

def strongCount (n j : ℕ) : ℕ := ∑ t ∈ range 8, (strongMarks n j t).card

theorem strong_escape (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    {S : Finset (ℕ × ℕ)} (hs : S.card ≤ 13) {l : Line} (hl : valid l) :
    ∃ t : ℕ, t < 8 ∧ ∃ s ∈ strongMarks n j t, (t,s) ∉ S ∧ ¬hit t s l := by
  have hh := outside_thirteen_and_line hij hj hbad hr (four_large hij hj hbad hr) hs hl
  by_contra! h
  apply hh.not_ge
  refine le_trans ?_ ((strongLoss_le (n:=n) (j:=j) (by omega)).trans
    (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 71892 ≤ 71908)))
  apply Nat.pow_le_pow_left
  apply Nat.le_of_dvd (strongLoss_pos (by omega))
  apply LineCover.charge (n:=n) (filter_subset _ _)
  intro p hp
  obtain ⟨hm,hout,hoff⟩ := mem_filter.mp hp
  obtain ⟨ht,hv,hn,hy,_⟩ := point hij hj hbad hm
  have hmk : j%p ∈ marks n j (n%p) := by
    obtain ⟨hpr,h8,_⟩ := PairMass.mem hm
    exact mem_image.mpr ⟨p,mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hpr,Nat.dvd_sub_mod n,by omega⟩,h8⟩,rfl⟩
  apply (Nat.dvd_gcd hn hy).trans
  apply weak_dvd ht (by omega)
  by_contra! hg
  exact hoff (h _ ht _ (mem_filter.mpr ⟨hmk,hg⟩) hout)

theorem strong_off_line (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) {l : Line} (hl : valid l) :
    14 ≤ ∑ t ∈ range 8, ((strongMarks n j t).filter fun s => ¬hit t s l).card := by
  by_contra! h
  let A := fun t => (strongMarks n j t).filter fun s => ¬hit t s l
  let B := (range 8).sigma A
  let S := B.image fun p => (p.1,p.2)
  have hc : S.card ≤ 13 := by
    apply card_image_le.trans
    unfold B
    rw [card_sigma]
    exact Nat.le_of_lt_succ h
  obtain ⟨t,ht,s,hs,hm,ho⟩ := strong_escape hij hj hbad hr hc hl
  exact hm (mem_image.mpr ⟨⟨t,s⟩,mem_sigma.mpr
    ⟨mem_range.mpr ht,mem_filter.mpr ⟨hs,ho⟩⟩,rfl⟩)

theorem strong_line_bound (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) {l : Line} (hl : valid l) :
    (∑ t ∈ range 8, ((strongMarks n j t).filter fun s => hit t s l).card) + 14 ≤
      strongCount n j := by
  apply (Nat.add_le_add_left (strong_off_line hij hj hbad hr hl) _).trans_eq
  rw [← sum_add_distrib]
  exact sum_congr rfl fun t _ =>
    card_filter_add_card_filter_not (s:=strongMarks n j t) (fun s => hit t s l)

theorem eighteen_strong_of_four (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hex : ∃ t ∈ ({3,4,6,7} : Finset ℕ), 4 ≤ (strongMarks n j t).card) :
    18 ≤ strongCount n j := by
  obtain ⟨t,ht,h4⟩ := hex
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
  exact (Nat.add_le_add_right h4' 14).trans (strong_line_bound hij hj hbad hr hv)

end Erdos699.Peaks.Eight.Solo
