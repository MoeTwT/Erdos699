module

public import Erdos699.EightPascalTransfer
public import Erdos699.EightPascalLoss5102

/-! # Reading a whole row from any one primitive entry

The product of a primitive entry and its column offset recovers the
lcm of all the grid gcds. Adjacent products have opposite residues.
-/

@[expose] public section
namespace Erdos699.PascalBlock
open Finset Peaks.Eight.Residual
set_option Elab.async false
set_option maxHeartbeats 1700000

def signal (n i j k a : ℕ) := (j-a) * prim n i j k a

variable {n i j k a p : ℕ} (hij : i ≤ j) (hj : j ≤ n/2)
include hij hj

theorem prim_positive (hk : k ≤ i) (ha : a ≤ k) : 0 < prim n i j k a := by
  have he := positive hij hj hk ha
  rw [← recover_prim ha] at he
  exact Nat.pos_of_mul_pos_left he

theorem signal_gcd (hk : k < i) (ha : a ≤ k) :
    Nat.gcd (n-k) (signal n i j k a) = common n j k := by
  rw [signal, ← primitive_transfer hij hj hk ha, ← common_times_loss hij hj hk,
    Nat.gcd_mul_left, (loss_coprime hij hj hk (Nat.succ_le_succ ha)).gcd_eq_one, Nat.mul_one]

theorem signal_adjacent (hk : k < i) (ha : a < k) :
    signal n i j k a + signal n i j k (a+1) = (n-k) * prim n i j k (a+1) := by
  rw [signal, signal, ← primitive_transfer hij hj hk ha.le,
    ← primitive_transfer hij hj hk (Nat.succ_le_of_lt ha), ← Nat.mul_add,
    ← prim_descend hij hj hk (Nat.succ_le_of_lt ha), ← Nat.mul_assoc, common_times_loss hij hj hk]

theorem signal_period_two (hk : k < i) (ha : a+2 ≤ k) :
    Nat.ModEq (n-k) (signal n i j k (a+2)) (signal n i j k a) := by
  have hh := signal_adjacent hij hj hk (show a+1 < k by omega)
  have ht := signal_adjacent hij hj hk (show a < k by omega)
  rw [Nat.add_comm] at ht
  apply Nat.ModEq.add_left_cancel' (signal n i j k (a+1))
  exact (congrArg (fun x => x % (n-k)) hh).trans (by
    rw [ht, Nat.mul_mod_right, Nat.mul_mod_right])

theorem signal_order (hk : k < i) (ha : a ≤ k) (hp : p ∣ loss n i j k) :
    (signal n i j k a).factorization p = shared n j k p := by
  have hnd : ¬ p ∣ prim n i j (k+1) (a+1) ∨ p = 1 := by
    by_cases h : p ∣ prim n i j (k+1) (a+1)
    · have ht := Nat.dvd_gcd hp h
      rw [(loss_coprime hij hj hk (Nat.succ_le_succ ha)).gcd_eq_one] at ht
      exact Or.inr (Nat.eq_one_of_dvd_one ht)
    exact Or.inl h
  have hz : (prim n i j (k+1) (a+1)).factorization p = 0 := by
    rcases hnd with h|rfl
    · exact Nat.factorization_eq_zero_of_not_dvd h
    exact Nat.factorization_eq_zero_of_not_prime _ (by decide)
  have hc := Nat.pos_of_dvd_of_pos (common_dvd n j k) (by omega : 0 < n-k)
  rw [signal, ← primitive_transfer hij hj hk ha,
    Nat.factorization_mul hc.ne' (prim_positive hij hj hk (Nat.succ_le_succ ha)).ne',
    add_apply, hz, Nat.add_zero, common_order (by omega : k < n)]

end Erdos699.PascalBlock
