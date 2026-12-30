module

public import Erdos699.EightPascalSignal
public import Erdos699.EightPrefixMass

/-! # Four simultaneous identities at independently chosen columns

Every peak prime divides the corresponding row loss. The order of
a primitive entry is exactly the deficit of that column from the
largest order in the row. This works for three placements.
-/

@[expose] public section
noncomputable section
namespace Erdos699.PascalBlock
open Finset Peaks Peaks.Slots Peaks.Eight Peaks.Eight.Residual
open ShortSpan Nine
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1000000000

variable {n j p : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))

include hij hj hbad

theorem peak_divides_loss (hr : Three.placement (residues n 3)) (hp : p ∈ indices 8) :
    p ∣ loss n 8 j (slot n p) := by
  have low := (sharp_score hij hj hbad hr).1
  have ht : (⟨1,1,1,1⟩ : Quad).LE (floor025 (residues n 3)) := by
    rcases hr with r|r|r <;> rw [r] <;> decide
  have split : ∀ a ∈ indices 8, a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 7 := by decide +kernel
  have he : 0 < effective n j (slot n p) p := by
    rcases split p hp with rfl|rfl|rfl|rfl
    · exact ht.1.trans low.1
    · exact ht.2.1.trans low.2.1
    · exact ht.2.2.1.trans low.2.2.1
    exact ht.2.2.2.trans low.2.2.2
  have ht := slot_lt n p
  have hq : p ∣ part n j p := by
    have hh := part_lower he
    unfold part remainderPow at hh ⊢
    apply dvd_pow_self
    intro hz
    rw [hz, pow_zero, one_pow] at hh
    exact (Nat.one_le_pow _ n (by omega)).not_gt hh
  rw [loss_formula hij.le hj ht]
  refine hq.trans ((Nat.dvd_div_iff_mul_dvd (common_dvd n j (slot n p))).mpr ?_)
  exact common_mul_dvd (j:=j) (mem_filter.mp hp).2 (by omega) (slot_dvd n p)

theorem peak_column_order (hr : Three.placement (residues n 3)) (hp : p ∈ indices 8)
    {a : ℕ} (ha : a ≤ slot n p) :
    (j-a).factorization p + (prim n 8 j (slot n p) a).factorization p =
      shared n j (slot n p) p := by
  have ht := slot_lt n p
  have he := signal_order hij.le hj ht ha (peak_divides_loss hij hj hbad hr hp)
  rw [signal, Nat.factorization_mul (by omega : j-a ≠ 0)
    (prim_positive hij.le hj ht.le ha).ne', add_apply] at he
  exact he

def columnPower (n j p a : ℕ) :=
  p ^ ((j-a).factorization p + (prim n 8 j (slot n p) a).factorization p)

theorem column_product (hr : Three.placement (residues n 3)) {a : ℕ → ℕ}
    (ha : ∀ p ∈ indices 8, a p ≤ slot n p) :
    (∏ p ∈ indices 8, columnPower n j p (a p)) = sharedMass n j := by
  apply prod_congr rfl
  intro p hp
  rw [columnPower, peak_column_order hij hj hbad hr hp (ha p hp)]
  rfl

theorem column_product5102 (hr : residues n 3 = ⟨5,1,0,2⟩) {a : ℕ → ℕ}
    (ha : ∀ p ∈ indices 8, a p ≤ slot n p) :
    (∏ p ∈ indices 8, columnPower n j p (a p)) ^ 1000000 < n^83342 := by
  rw [column_product hij hj hbad (Or.inr (Or.inl hr)) ha]
  exact (column_high5102 hij hj hbad hr).2.1

end Erdos699.PascalBlock
