module

public import Mathlib

/-! # Size and separation of the block sum -/

@[expose] public section
namespace Erdos699.BlockSum
open Finset
set_option Elab.async false

theorem total_lt {S : Finset ℕ} {m : ℕ} (hm : 0 < m) (w q : ℕ → ℕ)
    (h : ∀ p ∈ S, 2 * S.card * w p < q p) :
    (∑ p ∈ S, w p * (2 * (m / q p))) < m := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simpa [hS] using hm
  apply Nat.lt_of_mul_lt_mul_left (a := S.card)
  rw [Finset.mul_sum]
  calc
    _ < ∑ _p ∈ S, m := by
      apply sum_lt_sum_of_nonempty hS
      intro p hp
      rcases Nat.eq_zero_or_pos (m / q p) with he | he
      · simpa only [he, Nat.mul_zero] using hm
      calc
        _ = 2 * S.card * w p * (m / q p) := by ac_rfl
        _ < q p * (m / q p) := Nat.mul_lt_mul_of_pos_right (h p hp) he
        _ ≤ m := Nat.mul_div_le _ _
    _ = S.card * m := by rw [sum_const, smul_eq_mul]

theorem impossible {m T D : ℕ} (h : T ≡ D [MOD m]) (hl : D < T) (hu : T < m) : False := by
  change T % m = D % m at h
  rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt (hl.trans hu)] at h
  exact hl.ne h.symm

end Erdos699.BlockSum
