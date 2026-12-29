module

public import Erdos699.EightBalancePair
public import Erdos699.EightBalanceNine
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Reassigning two orders of vanishing

At 22 marks, double vanishing uses all 66 coefficients in degree ten.
Lowering two orders from two to one and raising a third to three
releases one coefficient. A row with five marks pays for this move.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Balance
open Finset MvPolynomial Solo ShortSpan

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1800000

def transfer (a b c x : GridPt) : ℕ :=
  if x = a then 1 else if x = b then 1 else if x = c then 3 else 2

variable {S : Finset GridPt} {a b c : GridPt} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
include ha hb hc hab hac hbc

theorem transfer_cost (hs : S.card = 22) :
    (∑ p ∈ S, transfer a b c p * (transfer a b c p + 1) / 2) = 65 := by
  have cost (p : GridPt) :
      transfer a b c p * (transfer a b c p + 1) / 2 +
        (if p = a then 2 else 0) + (if p = b then 2 else 0) =
      3 + (if p = c then 3 else 0) := by
    unfold transfer
    split_ifs <;> first | decide | grind
  have hs' := sum_congr (s₁:=S) rfl fun p _ => cost p
  simp only [sum_add_distrib,sum_ite_eq',ha,hb,hc,ite_true,sum_const,hs,smul_eq_mul] at hs'
  omega

theorem transfer_product (f : GridPt → ℕ) :
    (∏ p ∈ S, f p ^ transfer a b c p) * (f a * f b) =
      (∏ p ∈ S, f p)^2 * f c := by
  have balance (p : GridPt) :
      f p ^ transfer a b c p * ((if p = a then f p else 1) * (if p = b then f p else 1)) =
        f p ^ 2 * (if p = c then f p else 1) := by
    unfold transfer
    split_ifs <;> first | ring1 | grind
  have hs' := prod_congr (s₁:=S) rfl fun p _ => balance p
  simpa only [prod_mul_distrib,prod_ite_eq',ha,hb,hc,ite_true,prod_pow] using hs'

omit ha hb hc hab hac hbc in
private theorem gain {n h u v z : ℕ} (hn : 0 < n) (he : z * u = h^2 * v)
    (hm : n^5086888 < h^1000000) (hl : u^1000000 ≤ n^400001)
    (hh : n^247000 ≤ v^1000000) : n^(1000000*10+10) < z^1000000 := by
  by_contra! hle
  have hv : 0 < v^1000000 := lt_of_lt_of_le (pow_pos hn _) hh
  have h1 := Nat.mul_lt_mul_of_pos_right
    ((Nat.pow_lt_pow_left hm (by decide : 2 ≠ 0))) hv
  have h2 := (Nat.mul_le_mul_left _ hh).trans_lt h1
  rw [← pow_mul, ← pow_add, ← pow_mul, Nat.mul_comm 1000000 2, pow_mul, ← mul_pow, ← he,
    mul_pow] at h2
  apply h2.not_ge
  apply (Nat.mul_le_mul hle hl).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right hn (by decide)

variable {n j : ℕ}
variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hcount : strongCount n j = 22)
include hij hj hbad hr hcount

omit ha hb hc hab hac hbc in
theorem balanced_root :
    ∃ F : Biv, F ≠ 0 ∧ Decic F ∧ eval ![(n:ℤ),(j:ℤ)] F = 0 := by
  by_cases hsmall : ∀ t ∈ ({3,4,6,7} : Finset ℕ), (rowPoints n j t).card ≤ 4
  · exact sparse_root hij hj hbad hr hcount hsmall
  push Not at hsmall
  obtain ⟨t,ht,hl⟩ := hsmall
  have ht' : t < 8 := by simp at ht; omega
  have h3 := rowPoints_le hij hj hbad (by decide : 3 < 8)
  have hne : t ≠ 3 := by rintro rfl; omega
  obtain ⟨a,ha',b,hb',hab,hlow⟩ := light_pair hij hj hbad hr ht' hl
  rw [rowPoints_card] at h3
  obtain ⟨s,hs,_,_,hheavy⟩ := strong_heavy (E:=247000) hij hj hbad hr (by decide : 3 ∈
    ({3,4,6,7} : Finset ℕ)) h3 (by decide)
  have ha := rowPoints_subset ht' ha'
  have hb := rowPoints_subset ht' hb'
  have hc : (3,s) ∈ points n j := mem_points.mpr ⟨(by decide : 3 < 8),hs⟩
  have hac : a ≠ (3,s) := fun he => hne ((mem_rowPoints.mp ha').1.symm.trans (congrArg Prod.fst he))
  have hbc : b ≠ (3,s) := fun he => hne ((mem_rowPoints.mp hb').1.symm.trans (congrArg Prod.fst he))
  have hcost := transfer_cost ha hb hc hab hac hbc ((points_card n j).trans hcount)
  have hw := gain (by omega : 0 < n) (transfer_product ha hb hc hab hac hbc (weight n j))
    (mass22 hij hj hbad hr hcount) hlow hheavy
  obtain ⟨F,hf,df,bf,_,_,hF⟩ := weighted_decic_root_exists (m:=transfer a b (3,s))
    (T:=∅) (PeakBoundary.triple_large hij hj hbad hr) (by omega : 8 ≤ j) (by omega : j ≤ n)
    (by decide : 10 ≤ 10) (point_bounds hij hj hbad) (by rw [hcost]; decide) hw
  exact ⟨F,hf,⟨df,bf⟩,hF⟩

end Erdos699.Peaks.Eight.Quint.Balance
