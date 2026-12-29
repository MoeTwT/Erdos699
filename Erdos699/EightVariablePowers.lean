module

public import Erdos699.EightVariableRows
public import Erdos699.EightThirteenMass
import all Erdos699.Eight025FullCaps
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Product lower bounds using every label of a triangular row -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2000000000

private theorem normalize {a n Z Q x : ℕ} (ha : 0 < a) (hk : 840 ≤ a^10)
    (hn : a^100000000 ≤ n)
    (hp : 1 < n) (hd : n ≤ 840*Q*Z) (hQ : Q^1000000 ≤ n^x) :
    n^(999999-x) ≤ Z^1000000 := by
  have h840 : 840^1000000 ≤ n^1 := by
    rw [pow_one]
    apply (Nat.pow_le_pow_left hk 1000000).trans
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right ha (by decide)).trans hn
  have h := Nat.pow_le_pow_left hd 1000000
  rw [mul_pow,mul_pow] at h
  have H := h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul h840 hQ))
  rw [← pow_add] at H
  clear hn
  by_cases hx : x ≤ 999999
  · apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < n) (1+x))
    rw [← pow_add,show 1+x+(999999-x) = 1000000 by omega]
    exact H
  · rw [Nat.sub_eq_zero_of_le (by omega : 999999 ≤ x),pow_zero]
    exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hd; omega))

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad hr

theorem free_power {t : ℕ} (ht : t ∈ TwentyThree.frees) :
    n^999999 ≤ (productOn n j t)^1000000 := by
  have ht' : t < 8 := by simp [TwentyThree.frees] at ht; omega
  have hu : 0 < productOn n j t :=
    prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (by omega)
  have hd : n-t ∣ 420 * productOn n j t := by
    apply row_pay hij hj hbad ht' (Conic025.free hr ht)
    intro p hp s hs _
    exact dvd_prod_of_mem (fun u => Nat.gcd (n-t) (j-u)) (mem_range.mpr (by omega : s < t+1))
  have hv := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 420) hu) hd
  exact normalize (Q:=1) (x:=0) (by decide : 0 < 2) (by decide) (large hij hj hbad) (by omega) (by omega) (by simp)

theorem occupied_power {p t : ℕ} (hp : p ∈ Erdos699.Peaks.indices 8) (hslot : slot n p = t) :
    n^(999998 - low 9 1000000 n p) ≤ (productOn n j t)^1000000 := by
  have ht : t < 8 := hslot ▸ slot_lt n p
  have hw : Three.placement (Quad.pack (slot n)) := by rw [slot_pack hij hj hbad]; exact hr
  have hpeak (q : ℕ) (hq : q ∈ Erdos699.Peaks.indices 8) (he : slot n q = t) :
      top n 8 q ∣ top n 9 p := by
    obtain rfl := Quartic025.distinct hw hp hq (hslot.trans he.symm)
    apply pow_dvd_pow
    exact Finset.sup_le fun s hs => le_sup (f:=fun r => (n-r).factorization p)
      (range_mono (by decide : 8 ≤ 9) hs)
  let Z := ∏ u ∈ marks n j t, Nat.gcd (n-t) (j-u)
  have hZ : 0 < Z := prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (by omega)
  have hP : 0 < top n 9 p := pow_pos (mem_filter.mp hp).2.pos _
  have hd : n-t ≤ 420 * top n 9 p * Z :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide) hP) hZ)
      (marks_product_dvd hij hj hbad ht hpeak)
  have hsub : marks n j t ⊆ range (t+1) :=
    fun _ hs => mem_range.mpr (Nat.lt_succ_of_le (mark_le hij hj hbad ht hs))
  have hle : Z ≤ ∏ s ∈ range (t+1), Nat.gcd (n-t) (j-s) :=
    prod_le_prod_of_subset_of_one_le hsub (fun _ _ _ => Nat.gcd_pos_of_pos_left _ (by omega))
  have hcap : n ≤ 840 * top n 9 p * Z := by
    rw [show 840 = 2*420 by decide, Nat.mul_assoc 2, Nat.mul_assoc 2]
    exact (show n ≤ 2*(n-t) by omega).trans (Nat.mul_le_mul_left _ hd)
  have hn : 1 < n := by omega
  have hQ : top n 9 p ^ 1000000 ≤ n ^ levelAt 9 1000000 n p := Nat.le_pow_clog hn _
  exact (Nat.pow_le_pow_right (by omega : 0 < n) (by
    unfold low; omega : 999998 - low 9 1000000 n p ≤ 999999 - levelAt 9 1000000 n p)).trans
      ((normalize (by decide : 0 < 2) (by decide) (large hij hj hbad) hn hcap hQ).trans (Nat.pow_le_pow_left hle _))

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
