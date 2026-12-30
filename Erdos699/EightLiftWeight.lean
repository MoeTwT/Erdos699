module

public import Erdos699.EightLiftExtra
public import Erdos699.EightLiftGlobal
import all Erdos699.EightRamp

/-! # Weights on the two axes and their difference

The extra order can come from any of the three factors. Each prime
only has to supply the missing part once, in the integer Z.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.LiftDigit
open Finset Slots Residual
set_option Elab.async false
set_option maxHeartbeats 2600000

def fan (n j : ℕ) (w : ℕ → ℕ) := ∏ l ∈ range 15, line n j l ^ w l

def frame (n j : ℕ) (a b w : ℕ → ℕ) :=
  block j a * block (n-j) b * fan n j w

def bonus (a b w : ℕ → ℕ) (t s : ℕ) := least (a s) (b (t-s)) (w (tag t s))

def funded (n j Z : ℕ) (a b w : ℕ → ℕ) : Prop :=
  ∀ p t : ℕ, p.Prime → 8 < p → t < 8 → top n 8 p ∣ n-t → 0 < depth n 8 p →
    let s := j % top n 8 p
    covered n j Z p t s (depth n 8 p) (bonus a b w t s)

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include hij hj

theorem frame_le {A B D : ℕ} {a b w : ℕ → ℕ}
    (ha : ∑ s ∈ range 8, a s = A) (hb : ∑ s ∈ range 8, b s = B)
    (hw : ∑ l ∈ range 15, w l = D) : frame n j a b w ≤ n^(A+B+D) := by
  rw [frame, pow_add, pow_add]
  apply Nat.mul_le_mul (Nat.mul_le_mul (block_upper (by omega) ha) (block_upper (by omega) hb))
  rw [fan, ← hw, ← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro l hl
  have := mem_range.mp hl
  unfold line
  exact Nat.pow_le_pow_left (by omega) _

include hbad

theorem frame_pos (a b w : ℕ → ℕ) : 0 < frame n j a b w := by
  have hg := central_gap hij hj hbad
  apply Nat.mul_pos (Nat.mul_pos (block_pos (by omega) _) (block_pos (by omega) _))
  exact prod_pos fun l _ => pow_pos (by unfold line; omega) _

theorem label_of_top {p t : ℕ} (hp : p.Prime) (hp8 : 8 < p) (ht : t < 8)
    (hd : top n 8 p ∣ n-t) (he : 0 < depth n 8 p) :
    n % top n 8 p = t ∧ j % top n 8 p ≤ t ∧ p ∣ n.choose 8 := by
  have hq : 8 < p^depth n 8 p := hp8.trans_le (Nat.le_self_pow he.ne' p)
  have hn := residue (by omega : t ≤ n) (by omega : t < p^depth n 8 p) hd
  have hd8 : p ∣ n.choose 8 := E699B3.dvd_choose_of_digit hp (by omega) he
    (by rw [hn, Nat.mod_eq_of_lt hq]; exact ht)
  refine ⟨hn, ?_, hd8⟩
  change j % p^depth n 8 p ≤ t
  by_contra! hh
  have hdj := E699B3.dvd_choose_of_digit hp (by omega : j ≤ n) he (by omega)
  exact hbad ⟨p,hp,hp8.le,Nat.dvd_gcd hd8 hdj⟩

end Erdos699.Peaks.Eight.LiftDigit
