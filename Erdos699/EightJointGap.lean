module

public import Erdos699.EightJointBand
import all Erdos699.EightLineCoverLoss
import all Erdos699.EightKrawtchoukSize
import all Erdos699.EightPairMass

/-!
# Spacing between arbitrary allowed columns

A difference has only fifteen possible labels, regardless of the row.
At offset zero a common prime rules out a nonzero difference of size
at most seven. This makes every factor of the product nonzero.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm
open Finset Slots PairMass SplitSieve

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

variable {n j x y : ℕ}

private theorem gap_arithmetic {D U C : ℕ} (hn : 1 < n) (hc : C^1000000 ≤ n)
    (hu : U^1000000 ≤ n^2928088) (hl : n^8 ≤ C*U*D^15) : n^338127 < D^1000000 := by
  by_contra! h
  have hf := Nat.pow_le_pow_left hl 1000000
  rw [mul_pow, mul_pow, ← pow_mul D, Nat.mul_comm 15, pow_mul D] at hf
  have he := hf.trans (Nat.mul_le_mul (Nat.mul_le_mul hc hu) (Nat.pow_le_pow_left h 15))
  rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add] at he
  exact (Nat.pow_lt_pow_right hn (by decide : 2928088+1+338127*15 < 8*1000000)).not_ge he

theorem fifteen (h : Fails n j) {D : ℕ}
    (hd : (∏ p ∈ primes n, top n 8 p) ≤ (2*D)^15) : n^338127 < D^1000000 := by
  have hj := h.2.1
  have hij := h.1
  have hn : 14 ≤ n := by omega
  have hn' : 1 < n := by omega
  have ha := large hij hj h.2.2
  have hm := Krawtchouk.peak_total ha hn
  have hc := PairMass.scale (by decide : 0 < 2) ha
  have hc' := LineCover.choose_mass (lt_of_lt_of_le (by decide : 8 < 14) hn)
  have hp : 0 < ∏ p ∈ primes n, top n 8 p := prod_pos fun _ hq => pow_pos (PairMass.mem hq).1.pos _
  have hl : n^8 ≤ 2^24 * n.choose 8 := calc
    _ ≤ (2*(n+1-8))^8 := Nat.pow_le_pow_left (by clear ha hc; omega) _
    _ ≤ (2^8 * (8:ℕ).factorial) * n.choose 8 := by
      rw [mul_pow, mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n 8)
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  change (mass n 8)^1000000 ≤ n^2928088 at hm
  refine gap_arithmetic hn' hc hm (hl.trans ?_)
  refine (Nat.mul_le_mul_left _ ((Nat.le_of_dvd (Nat.mul_pos (mass_pos n 8) hp) hc').trans
    (Nat.mul_le_mul_left _ hd))).trans ?_
  rw [mul_pow]
  calc
    _ = (2^24*2^15) * mass n 8 * D^15 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem spacing (h : Fails n j) (hx : Allowed n x) (hy : Allowed n y) (hlt : x < y) :
    n^338127 < (y-x)^1000000 := by
  obtain ⟨q,_,hq,_,hdiv⟩ := common h
  have hD := hq.trans (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
    (Nat.dvd_sub (hdiv _ hy) (hdiv _ hx)))
  let f := fun i : ℕ => ((y:ℤ)-x-((i:ℤ)-7)).natAbs
  have hpos : 0 < ∏ i ∈ range 15, f i := by
    refine prod_pos fun i hi => ?_
    have := mem_range.mp hi
    unfold f
    omega
  apply fifteen h
  refine le_trans (Nat.le_of_dvd hpos (all_dvd ?_)) ?_
  swap
  · exact (prod_le_pow_card (range 15) f (2*(y-x)) (fun i hi => by
      have := mem_range.mp hi
      unfold f
      omega)).trans_eq (by rw [card_range])
  intro p hp
  obtain ⟨ht,_,_,_,_⟩ := point h.1 h.2.1 h.2.2 hp
  obtain ⟨hr,hdx⟩ := hx.2 p hp
  obtain ⟨hs,hdy⟩ := hy.2 p hp
  let i := y%p+7-x%p
  have hi : i ∈ range 15 := mem_range.mpr (by unfold i; omega)
  apply dvd_trans _ (dvd_prod_of_mem f hi)
  have hz : (top n 8 p:ℤ) ∣ (y:ℤ)-x-((i:ℤ)-7) := by
    rw [show (y:ℤ)-x-((i:ℤ)-7) = ((y:ℤ)-(y%p:ℕ))-((x:ℤ)-(x%p:ℕ)) by unfold i; omega]
    exact dvd_sub (cast_dvd hdy) (cast_dvd hdx)
  exact Int.natAbs_dvd_natAbs.mpr hz

end Erdos699.Peaks.Eight.JointForm
