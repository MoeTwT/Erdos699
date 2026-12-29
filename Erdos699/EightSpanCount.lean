module

public import Erdos699.EightSpanGap
public import Erdos699.EightSpanSpeed
public import Erdos699.EightTransferCount

/-!
# A uniform row count from two uses of the same surplus

The endpoint span uses the extra depth at both ends of a chain.
The lower separation applies at each step, even across placements.
Only the sum of the proved costs over the finite grid is computed.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Span
open Finset Nine ProfileSpeed.Refined
open Centered (reduced stays_reduced)
open Transfer (lengthBound length_spec)

set_option Elab.async false
set_option maxHeartbeats 26000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1000000000

def rate (t : Cell) := max (16*4000004) (13*speed t)

def cost (t : Cell) := lengthBound (limit t) (rate t) (13*4000004)
  [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28]

theorem cost_spec (t : Cell) :
    limit t * (13*4000004)^(cost t) ≤ (rate t)^(cost t) := by
  apply length_spec
  exact (Nat.mul_le_mul_right _ (min_le_left 394 _)).trans ((by decide :
    394*(13*4000004)^29 ≤ (16*4000004)^29).trans (Nat.pow_le_pow_left (le_max_left _ _) _))

theorem extra_count : (reduced.filter (fun t => 0 < extra t)).card = 134 := by decide +kernel

theorem total_cost : (∑ t ∈ reduced, cost t) = 4102 := by decide +kernel

theorem count_ge_seven {s : Finset ℕ}
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 4102 := by
  have hb (n : ℕ) (hn : n ∈ s) : ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
    obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
    obtain rfl := failure_ge_seven hi hij hj h
    exact ⟨j,hij,hj,h⟩
  let f := fun n => pairedProfile (levels n)
  have hf : (s : Set ℕ).MapsTo f reduced := by
    intro n hn
    obtain ⟨j,hij,hj,h⟩ := hb n hn
    exact stays_reduced hij hj h
  rw [← total_cost, card_eq_sum_card_fiberwise hf]
  refine sum_le_sum ?_
  intro t _
  let z := s.filter fun n => f n = t
  have sub : z ⊆ s := filter_subset _ _
  have eq {n : ℕ} (hn : n ∈ z) : pairedProfile (levels n) = t := (mem_filter.mp hn).2
  change z.card ≤ cost t
  rcases z.eq_empty_or_nonempty with hz | hz
  · simp [hz]
  let a := z.min' hz
  have ha : a ∈ z := z.min'_mem hz
  obtain ⟨j,hij,hj,h⟩ := hb a (sub ha)
  have ha0 : 0 < a := by omega
  refine Layers.Potential.weighted_chain (s:=z) (A:=a) (Z:=limit t)
    (P:=rate t) (Q:=13*4000004) (L:=1) (H:=1) (fun _ => 1)
    ha0 (by decide) (by decide) (fun _ _ => ⟨le_rfl,le_rfl⟩) ?_ ?_ ?_
  · simpa only [mul_one,one_mul] using cost_spec t
  · intro m hm
    obtain ⟨l,hil,hl,h'⟩ := hb m (sub hm)
    have hh := gap hij hj h hil hl h' ((eq ha).trans (eq hm).symm)
    rw [eq ha] at hh
    exact ⟨z.min'_le _ hm, hh⟩
  · intro n hn m hm hlt
    obtain ⟨j₁,hi₁,hj₁,h₁⟩ := hb n (sub hn)
    obtain ⟨j₂,hi₂,hj₂,h₂⟩ := hb m (sub hm)
    have he := (eq hn).trans (eq hm).symm
    simp only [mul_one,rate]
    rcases le_total (16*4000004) (13*speed t) with hw|hw
    · rw [max_eq_right hw, mul_comm 13 _, pow_mul, mul_comm 13 _, pow_mul m]
      have hu := separation hi₁ hj₁ h₁ hi₂ hj₂ h₂ hlt he
      rw [eq hn] at hu
      exact Nat.pow_le_pow_left hu _
    · rw [max_eq_left hw, pow_mul, pow_mul m]
      exact Nat.pow_le_pow_left (Affine.separation hi₁ hj₁ h₁ hi₂ hj₂ h₂ hlt he) _

end Erdos699.Peaks.Eight.Span
