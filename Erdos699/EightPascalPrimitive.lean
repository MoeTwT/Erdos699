module

public import Erdos699.EightPascalBlock
public import Mathlib.Algebra.GCDMonoid.Finset

/-! # Primitive rows of a normalized Pascal block

The content of a row divides the content of the row above it.
The quotient is coprime to every primitive entry in the lower row.
-/

@[expose] public section
namespace Erdos699.PascalBlock
open Finset
set_option Elab.async false
set_option maxHeartbeats 1600000

def rowGcd (n i j k : ℕ) : ℕ := (range (k+1)).gcd (entry n i j k)
def prim (n i j k a : ℕ) : ℕ := entry n i j k a / rowGcd n i j k
def loss (n i j k : ℕ) : ℕ := rowGcd n i j k / rowGcd n i j (k+1)

variable {n i j k a p : ℕ} (hij : i ≤ j) (hj : j ≤ n/2)

theorem rowGcd_dvd (ha : a ≤ k) : rowGcd n i j k ∣ entry n i j k a :=
  Finset.gcd_dvd (mem_range.mpr (Nat.lt_succ_of_le ha))

theorem recover_prim (ha : a ≤ k) :
    rowGcd n i j k * prim n i j k a = entry n i j k a :=
  Nat.mul_div_cancel' (rowGcd_dvd ha)

include hij hj

theorem rowGcd_pos (hk : k ≤ i) : 0 < rowGcd n i j k :=
  Nat.pos_of_dvd_of_pos (rowGcd_dvd (Nat.zero_le k)) (positive hij hj hk (Nat.zero_le k))

theorem prim_gcd (hk : k ≤ i) : (range (k+1)).gcd (prim n i j k) = 1 :=
  Finset.gcd_div_eq_one (f := entry n i j k) (mem_range.mpr (Nat.succ_pos k))
    (positive hij hj hk (Nat.zero_le k)).ne'

theorem rowGcd_step (hk : k < i) : rowGcd n i j (k+1) ∣ rowGcd n i j k := by
  apply Finset.dvd_gcd
  intro a ha
  have ha' := Nat.le_of_lt_succ (mem_range.mp ha)
  rw [descend hij hj hk ha']
  exact dvd_add (rowGcd_dvd (by omega)) (rowGcd_dvd (by omega))

theorem recover_loss (hk : k < i) :
    rowGcd n i j (k+1) * loss n i j k = rowGcd n i j k :=
  Nat.mul_div_cancel' (rowGcd_step hij hj hk)

theorem loss_dvd_seed (hk : k < i) : loss n i j k ∣ seed n i j :=
  dvd_apex hij hj hk.le (fun a ha =>
    (show loss n i j k ∣ rowGcd n i j k by
      rw [← recover_loss hij hj hk]
      exact dvd_mul_left _ _).trans (rowGcd_dvd ha))

theorem prim_descend (hk : k < i) (ha : a ≤ k) :
    loss n i j k * prim n i j k a =
      prim n i j (k+1) a + prim n i j (k+1) (a+1) := by
  apply Nat.eq_of_mul_eq_mul_left (rowGcd_pos hij hj hk)
  rw [← Nat.mul_assoc, recover_loss hij hj hk, recover_prim ha, Nat.mul_add,
    recover_prim (by omega : a ≤ k+1), recover_prim (by omega : a+1 ≤ k+1)]
  exact descend hij hj hk ha

theorem prim_step (hk : k < i) (ha : a ≤ k) :
    (n-k) * prim n i j (k+1) (a+1) =
      (j-a) * (loss n i j k * prim n i j k a) := by
  apply Nat.eq_of_mul_eq_mul_left (rowGcd_pos hij hj hk)
  rw [Nat.mul_left_comm, recover_prim (by omega : a+1 ≤ k+1),
    Nat.mul_left_comm (rowGcd n i j (k+1)), ← Nat.mul_assoc (rowGcd n i j (k+1)),
    recover_loss hij hj hk, recover_prim ha]
  exact step hij hj hk ha

theorem loss_coprime (hk : k < i) (ha : a ≤ k+1) :
    Nat.Coprime (loss n i j k) (prim n i j (k+1) a) := by
  apply Nat.coprime_of_dvd
  intro p hp hpl hpa
  have eq (b : ℕ) (hb : b ≤ k+1) :
      p ∣ prim n i j (k+1) b ↔ p ∣ prim n i j (k+1) 0 := by
    induction b with
    | zero => exact Iff.rfl
    | succ b ih =>
      have ht := dvd_mul_of_dvd_left hpl (prim n i j k b)
      rw [prim_descend hij hj hk (by omega : b ≤ k)] at ht
      exact Iff.trans ⟨fun h => (Nat.dvd_add_iff_left h).mpr ht,
        fun h => (Nat.dvd_add_iff_right h).mpr ht⟩ (ih (by omega))
  apply hp.ne_one
  apply Nat.eq_one_of_dvd_one
  rw [← prim_gcd hij hj hk]
  exact Finset.dvd_gcd fun b hb =>
    (eq b (Nat.le_of_lt_succ (mem_range.mp hb))).mpr ((eq a ha).mp hpa)

theorem loss_dvd (hk : k < i) : loss n i j k ∣ n-k := by
  apply (loss_coprime hij hj hk (Nat.succ_le_succ (Nat.zero_le k))).dvd_of_dvd_mul_right
  rw [prim_step hij hj hk (Nat.zero_le k)]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem loss_prime_power (hk : k < i) (_ : p.Prime) (hpl : p ∣ loss n i j k)
    {e : ℕ} (he : j % p^e ≤ k) : p^(e+1) ∣ n-k := by
  have hc := (loss_coprime hij hj hk (Nat.succ_le_succ he)).of_dvd_left hpl
  apply (hc.pow_left (e+1)).dvd_of_dvd_mul_right
  rw [prim_step hij hj hk he, pow_succ]
  exact Nat.mul_dvd_mul (Nat.dvd_sub_mod j) (dvd_mul_of_dvd_left hpl _)

end Erdos699.PascalBlock
