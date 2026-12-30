module

public import Erdos699.Eight025JointBase
public import Erdos699.EightHighTotal5102
public import Erdos699.EightRamp
import all Erdos699.EightRamp

/-! # An obstruction from estimates at every large prime

The local hypotheses concern only the actual prime powers in the row.
The four prescribed weights price the small primes, leaving the other
four weights free.  A further factor of size at most n^(1/5) is allowed.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.LiftDigit
open Finset Slots Nine Residual
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000000000

private theorem peak_limit {n j : ℕ} {m : ℕ → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hw : m 0 = 91 ∧ m 1 = 77 ∧ m 2 = 58 ∧ m 5 = 33) :
    (∏ p ∈ indices 8, top n 8 p ^ m (slot n p))^1000000 ≤ n^185750259 := by
  have hs := (slot_pack hij hj hbad).trans hr
  have he : (∏ p ∈ indices 8, top n 8 p ^ m (slot n p)) =
      ∏ p ∈ indices 8, top n 8 p ^ FlatThree.P87.m (slot n p) := by
    apply prod_congr rfl
    intro p hp
    rcases four_cases hp with rfl|rfl|rfl|rfl
    · rw [show slot n 2 = 5 from congrArg Quad.a hs, hw.2.2.2,
        show FlatThree.P87.m 5 = 33 by decide +kernel]
    · rw [show slot n 3 = 1 from congrArg Quad.b hs, hw.2.1,
        show FlatThree.P87.m 1 = 77 by decide +kernel]
    · rw [show slot n 5 = 0 from congrArg Quad.c hs, hw.1,
        show FlatThree.P87.m 0 = 91 by decide +kernel]
    · rw [show slot n 7 = 2 from congrArg Quad.d hs, hw.2.2.1,
        show FlatThree.P87.m 2 = 58 by decide +kernel]
  rw [he]
  have hcap := (PeakBoundary.high_total5102 hij hj hbad hr).2
  have h0 : 1 < n := by omega
  have hp := bound_peaks h0
  rw [hs, show (⟨5,1,0,2⟩ : Quad).map FlatThree.P87.m = ⟨33,77,91,58⟩
    by decide +kernel] at hp
  apply hp.trans
  apply Nat.pow_le_pow_right (Nat.zero_lt_of_lt h0)
  change 33*(levels n).a + 77*(levels n).b + 91*(levels n).c + 58*(levels n).d + 259 ≤ 185750259
  omega

private theorem global_raw {n F D M C Z : ℕ} {m : ℕ → ℕ}
    (hn : 16 ≤ n) (hm : ∑ s ∈ range 8, m s = M) (hD : D+186 ≤ M)
    (hf : 0 < F) (hb : F ≤ C * n^D * Z)
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      m t * depth n 8 p ≤ F.factorization p) :
    n^186 ≤ 840^M * C * Z * ∏ p ∈ indices 8, top n 8 p ^ m (slot n p) := by
  have h1 : n^M ≤ 2^M * block n m := by
    rw [← hm, block, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_le_prod
    intro s hs
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs; omega) _
  have h11 := hv 11 (slot n 11) (by decide) (by decide) (slot_lt n 11) (slot_dvd n 11)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < n) D)
  calc
    _ ≤ n^M := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ 2^M * (F * toll 11 n M (slot n) m) :=
      h1.trans (Nat.mul_le_mul_left _ (sizes (by omega) hm hf h11 hv (slot_lt n) (slot_dvd n)))
    _ ≤ 2^M * (C * n^D * Z * toll 11 n M (slot n) m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
    _ = _ := by
      rw [toll_eq, show (indices 8).filter (· ≠ 11) = indices 8 by decide +kernel,
        show (840 : ℕ) = 2*420 by decide, mul_pow]
      exact (show ∀ a b c d e f : ℕ, a * (b*c*d*(e*f)) = a*e*b*d*f*c by
        intros; ring) _ _ _ _ _ _

private theorem global_scale {n x M P Z : ℕ} (h0 : 1 < n) (hx : 0 < x)
    (hn : x^100000000 ≤ n) (hc : 840 ≤ x^10) (hM : M ≤ 600)
    (hw : n^186 ≤ 840^M * x^2000013 * Z * P)
    (hz : Z^1000000 ≤ n^200000) (hp : P^1000000 ≤ n^185750259) : False := by
  have ha : 840^M * x^2000013 ≤ x^2006013 := by
    rw [show 2006013 = 6000 + 2000013 by decide, pow_add]
    apply Nat.mul_le_mul_right
    apply (Nat.pow_le_pow_left hc M).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hx (by omega)
  have ht : (x^2006013)^1000000 ≤ n^20061 := by
    apply le_trans _ (Nat.pow_le_pow_left hn 20061)
    rw [show 100000000 = 100 * 1000000 by decide, pow_mul x 100,
      pow_right_comm (x^100) 1000000 20061, ← pow_mul x 100]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right hx (by decide)) _
  have hu := Nat.pow_le_pow_left (hw.trans
    (Nat.mul_le_mul_right P (Nat.mul_le_mul_right Z ha))) 1000000
  rw [mul_pow, mul_pow, ← pow_mul n] at hu
  have hh := hu.trans (Nat.mul_le_mul (Nat.mul_le_mul ht hz) hp)
  rw [← pow_add, ← pow_add] at hh
  exact (Nat.pow_lt_pow_right h0 (by decide : 20061 + 200000 + 185750259 < 186*1000000)).not_ge hh

theorem global_obstruction_with {n j F D M Z : ℕ} {m : ℕ → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hm : ∑ s ∈ range 8, m s = M) (hM : M ≤ 600) (hD : D+186 ≤ M)
    (hw : m 0 = 91 ∧ m 1 = 77 ∧ m 2 = 58 ∧ m 5 = 33)
    (hf : 0 < F) (hb : F ≤ 2^2000013 * n^D * Z) (hz : Z^1000000 ≤ n^200000)
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      m t * depth n 8 p ≤ F.factorization p) : False :=
  global_scale (by clear * - hij hj; omega : 1 < n) (by decide : 0 < 2) (large hij hj hbad) (by decide) hM
    (global_raw (by clear * - hij hj; omega) hm hD hf hb hv) hz (peak_limit hij hj hbad hr hw)

theorem global_obstruction {n j F D M : ℕ} {m : ℕ → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hm : ∑ s ∈ range 8, m s = M) (hM : M ≤ 600) (hD : D+186 ≤ M)
    (hw : m 0 = 91 ∧ m 1 = 77 ∧ m 2 = 58 ∧ m 5 = 33)
    (hf : 0 < F) (hb : F ≤ 2^2000013 * n^D)
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      m t * depth n 8 p ≤ F.factorization p) : False := by
  apply global_obstruction_with (Z:=1) hij hj hbad hr hm hM hD hw hf _ _ hv
  · rw [Nat.mul_one]
    exact hb
  rw [one_pow]
  exact pow_pos (by clear * - hij hj; omega : 0 < n) _

end Erdos699.Peaks.Eight.LiftDigit
