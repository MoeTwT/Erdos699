module

public import Erdos699.Eight025BandsA
public import Erdos699.Eight025BandsB
public import Erdos699.Eight025BandsC
public import Erdos699.EightOrdThreeBounds
public import Erdos699.EightOrdTwoBounds
public import Erdos699.EightSpacing
import all Erdos699.EightResidualBounds
import all Erdos699.FourteenSound

/-!
# A height bound for 2015, 5102, 1025 and 0216

The first two normalized levels in these four orders are at least 590000.
On each interval this places both prime-power peaks above the threshold
checked by the corresponding modular inverse certificate.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.OrdThree
open Nine NineLarge

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000

private theorem lift_pair {n t a b : ℕ} (hn : 14 ≤ n)
    (h2 : 590000 ≤ (levels n).a) (h3 : 590000 ≤ (levels n).b)
    (ha : 2^a ≤ n) (ht : t*1000000 < a*590000)
    (hc : FourteenCRT.pair t b 3 2 (exponent 3 t) t = true) :
    2^b ≤ n := by
  by_contra! hb
  have h {p : ℕ} (hp : 0 < p) (hl : 590000 ≤ low 9 1000000 n p) :
      2^t < NineCRT.peak n p := by
    have htop : 2^t < Slots.top n 9 p := by
      apply (Nat.pow_lt_pow_iff_left (by decide : 1000000 ≠ 0)).mp
      calc
        _ = 2^(t*1000000) := (pow_mul _ _ _).symm
        _ < 2^(a * low 9 1000000 n p) :=
          Nat.pow_lt_pow_right (by decide) (ht.trans_le (Nat.mul_le_mul_left _ hl))
        _ ≤ n ^ low 9 1000000 n p := by rw [pow_mul]; exact Nat.pow_le_pow_left ha _
        _ ≤ _ := low_pow _ _ _ hp
    apply htop.trans_le
    apply Nat.pow_le_pow_right hp
    exact Finset.sup_le fun r hr =>
      Finset.le_sup (f := fun u => (n-u).factorization p)
        (Finset.range_mono (by decide : 9 ≤ 14) hr)
  rcases FourteenCRT.pair_sound hn hb hc with h3' | h2'
  · exact (h (by decide : 0 < 3) h3).not_ge h3'
  · exact (h (by decide : 0 < 2) h2).not_ge h2'

theorem height_of_two_three {n : ℕ} (h100 : 2^100000000 ≤ n) (hn : 14 ≤ n)
    (h2 : 590000 ≤ (levels n).a) (h3 : 590000 ≤ (levels n).b) :
    2^500000000 ≤ n := by
  have h117 := lift_pair hn h2 h3 h100 (by decide) pair_100_117
  have h138 := lift_pair hn h2 h3 h117 (by decide) pair_117_138
  have h162 := lift_pair hn h2 h3 h138 (by decide) pair_138_162
  have h191 := lift_pair hn h2 h3 h162 (by decide) pair_162_191
  have h225 := lift_pair hn h2 h3 h191 (by decide) pair_191_225
  have h265 := lift_pair hn h2 h3 h225 (by decide) pair_225_265
  have h312 := lift_pair hn h2 h3 h265 (by decide) pair_265_312
  have h368 := lift_pair hn h2 h3 h312 (by decide) pair_312_368
  have h434 := lift_pair hn h2 h3 h368 (by decide) pair_368_434
  exact lift_pair hn h2 h3 h434 (by decide) pair_434_500

end Erdos699.Peaks.Eight.OrdThree

namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option Elab.async false
set_option maxHeartbeats 5000000

def highPlacement (w : Quad) : Prop :=
  w = ⟨2,0,1,5⟩ ∨ w = ⟨5,1,0,2⟩ ∨ w = ⟨1,0,2,5⟩ ∨ w = ⟨0,2,1,6⟩

theorem high_levels {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : highPlacement (residues n 3)) :
    590000 ≤ (levels n).a ∧ 599000 ≤ (levels n).b ∧
    553000 ≤ (levels n).c ∧ 522000 ≤ (levels n).d := by
  obtain ⟨pos,ht,hd,hw⟩ := Residual.positions hij hj hbad (rfl : residues n 3 = residues n 3)
  have hs : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  rw [hw] at hin
  rcases hr with h | h | h | h
  · rw [h] at hw hin
    have hx := Ord2015.levels_lower hij hj hbad ht hd hw hin
    clear * - hx
    omega
  · rw [h] at hw hin
    have hx := Ord5102.levels_lower hij hj hbad ht hd hw hin
    clear * - hx
    omega
  · rw [h] at hw hin
    have hx := Ord1025.levels_lower hij hj hbad ht hd hw hin
    clear * - hx
    omega
  · rw [h] at hw hin
    have hx := Ord0216.levels_lower hij hj hbad ht hd hw hin
    clear * - hx
    omega

theorem high_height {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : highPlacement (residues n 3)) : 2^500000000 ≤ n := by
  have hx := high_levels hij hj hbad hr
  exact OrdThree.height_of_two_three (large hij hj hbad) (by omega) hx.1
    ((by decide : 590000 ≤ 599000).trans hx.2.1)

theorem order2015_large {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,1,5⟩) : 2^500000000 ≤ n :=
  high_height hij hj hbad (Or.inl hr)

theorem order5102_large {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) : 2^500000000 ≤ n :=
  high_height hij hj hbad (Or.inr (Or.inl hr))

theorem order1025_large {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨1,0,2,5⟩) : 2^500000000 ≤ n :=
  high_height hij hj hbad (Or.inr (Or.inr (Or.inl hr)))

theorem order0216_large_500 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨0,2,1,6⟩) : 2^500000000 ≤ n :=
  high_height hij hj hbad (Or.inr (Or.inr (Or.inr hr)))

end Erdos699.CyclicEight
