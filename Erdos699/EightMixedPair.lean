module

public import Erdos699.EightAbsProfile
import all Erdos699.EightGrowth

/-!
# A stronger affine estimate from rescaled overlap

Measure the two rows in units of one sixteenth of the larger height.
If all six pair sums are small and one coordinate is limited by the
larger row, the overlap bound fails. Otherwise every coordinate is
limited by the smaller row and the total bound for that row fails.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option maxHeartbeats 3200000
set_option exponentiation.threshold 1000000000

namespace MixedPair

private theorem charge {a b c d u v w z : ℕ}
    (hab : a+b < 16010000) (hac : a+c < 16010000) (_had : a+d < 16010000)
    (hbc : b+c < 16010000) (hbd : b+d < 16010000) (hcd : c+d < 16010000)
    (hu : 16*u ≤ a) (hv : 13*v ≤ b) (hw : 13*w ≤ c) (hz : 13*z ≤ d) :
    u+v+w+z < 2350000 := by
  omega

private def scaled (x y : ℕ) := min (13*x) (16*y)

private theorem scale_min (x y : ℕ) : 13*min x y ≤ scaled x y :=
  le_min (Nat.mul_le_mul_left _ (min_le_left _ _))
    (Nat.mul_le_mul (by decide) (min_le_right _ _))

private theorem high_pair {x y : Quad} (hx : 2470584 ≤ x.sum)
    (ho : 2350000 ≤ min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d) :
    let a := scaled x.a y.a
    let b := scaled x.b y.b
    let c := scaled x.c y.c
    let d := scaled x.d y.d
    16010000 ≤ a+b ∨ 16010000 ≤ a+c ∨ 16010000 ≤ a+d ∨
    16010000 ≤ b+c ∨ 16010000 ≤ b+d ∨ 16010000 ≤ c+d := by
  dsimp only
  by_contra! h
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := h
  have sa := scale_min x.a y.a
  have sb := scale_min x.b y.b
  have sc := scale_min x.c y.c
  have sd := scale_min x.d y.d
  have step {a b : ℕ} (hh : ¬ 16*min a b ≤ scaled a b) : 13*a ≤ scaled a b := by
    unfold scaled at *
    omega
  have ha : 13*x.a ≤ scaled x.a y.a := step fun h =>
    ho.not_gt (charge hab hac had hbc hbd hcd h sb sc sd)
  have hb : 13*x.b ≤ scaled x.b y.b := by
    apply step
    intro h
    have h' := charge (Nat.add_comm _ _ ▸ hab : scaled x.b y.b + scaled x.a y.a < 16010000)
      hbc hbd hac had hcd h sa sc sd
    omega
  have hc : 13*x.c ≤ scaled x.c y.c := by
    apply step
    intro h
    have h' := charge (by rwa [Nat.add_comm] : scaled x.c y.c + scaled x.a y.a < 16010000)
      (by rwa [Nat.add_comm] : scaled x.c y.c + scaled x.b y.b < 16010000) hcd
      hab had hbd h sa sb sd
    omega
  have hd : 13*x.d ≤ scaled x.d y.d := by
    apply step
    intro h
    have h' := charge (by rwa [Nat.add_comm] : scaled x.d y.d + scaled x.a y.a < 16010000)
      (by rwa [Nat.add_comm] : scaled x.d y.d + scaled x.b y.b < 16010000)
      (by rwa [Nat.add_comm] : scaled x.d y.d + scaled x.c y.c < 16010000)
      hab hac hbc h sa sb sc
    omega
  unfold Quad.sum at hx
  omega

private theorem absorb {n m s b : ℕ} (hb : 0 < b) (hs : s ≤ b^5)
    (hn : b^100000000 ≤ n) (hlt : n < m) :
    (s*m)^16000000 < m^16010000 := by
  have h : s^1600 < m := lt_of_le_of_lt (le_trans
      (Nat.pow_le_pow_left hs 1600)
      (by rw [← pow_mul]; exact (Nat.pow_le_pow_right hb (by decide)).trans hn)) hlt
  have hm : 0 < m := Nat.zero_lt_of_lt hlt
  have ht := (Nat.pow_lt_pow_iff_left (by decide : 10000 ≠ 0)).mpr h
  rw [← pow_mul] at ht
  rw [mul_pow, show 16010000 = 10000 + 16000000 by decide, pow_add]
  exact Nat.mul_lt_mul_of_pos_right ht (pow_pos hm _)

end MixedPair

open MixedPair in
theorem profile_pair_strong {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hlt : n < m) (he : pairedProfile (levels n) = pairedProfile (levels m))
    (hclose : m^13 < n^16) :
    ∃ p ∈ indices 8, ∃ q ∈ indices 8, p ≠ q ∧
      21*m < p ^ min (depth n 9 p) (depth m 9 p) *
        q ^ min (depth n 9 q) (depth m 9 q) := by
  have hm : 0 < m := Nat.zero_lt_of_lt hlt
  let w (p : ℕ) := scaled (low 9 1000000 n p) (low 9 1000000 m p)
  have hx := paired_bounds hij hj hbad
  have hu := high_pair hx.1 (paired_overlap hx (paired_bounds hik hk hbad') he)
  have hw : ∃ p ∈ indices 8, ∃ q ∈ indices 8, p ≠ q ∧ 16010000 ≤ w p + w q := by
    rcases hu with h|h|h|h|h|h
    · exact ⟨2,by decide,3,by decide,by decide,h⟩
    · exact ⟨2,by decide,5,by decide,by decide,h⟩
    · exact ⟨2,by decide,7,by decide,by decide,h⟩
    · exact ⟨3,by decide,5,by decide,by decide,h⟩
    · exact ⟨3,by decide,7,by decide,by decide,h⟩
    · exact ⟨5,by decide,7,by decide,by decide,h⟩
  obtain ⟨p,hp,q,hq,hne,hpq⟩ := hw
  refine ⟨p,hp,q,hq,hne,?_⟩
  have step (r : ℕ) (hr : r ∈ indices 8) :
      m ^ w r ≤ commonPower n m r ^ 16000000 :=
    common_lower (Finset.mem_filter.mp hr).2.pos hm hclose.le le_rfl
  have hprod := Nat.mul_le_mul (step p hp) (step q hq)
  rw [← pow_add, ← mul_pow] at hprod
  apply (Nat.pow_lt_pow_iff_left (by decide : 16000000 ≠ 0)).mp
  exact (absorb (by decide : 0 < 2) (by decide : 21 ≤ 2^5) (large hij hj hbad) hlt).trans_le
    ((Nat.pow_le_pow_right hm hpq).trans hprod)

end Erdos699.Peaks.Eight
