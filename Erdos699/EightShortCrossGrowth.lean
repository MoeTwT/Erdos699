module

public import Erdos699.EightShortBudget
public import Erdos699.EightGrowth
import all Erdos699.EightGrowth

/-!
# Growth from the common positions at 2 and 5

For the orders 0612 and 0216 only two residues need to agree. If the
larger row were too small, the two common prime powers dividing the
difference would already have product greater than that row.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ShortSpan
open Slots Nine

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1500000000
set_option Elab.async false

private theorem cross_sum {x y : Quad} (hx : BandBounds x) (hy : BandBounds y)
    (hs : 1475000 ≤ x.a + x.c) :
    1000000*1474 < min (1000*x.a) (1474*y.a) + min (1000*x.c) (1474*y.c) := by
  obtain ⟨ha, _, hc, _⟩ := hx
  obtain ⟨ha', _, hc', _⟩ := hy
  omega

theorem cross_growth {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hlt : n < m) (ha : (residues n 3).a = (residues m 3).a)
    (hc : (residues n 3).c = (residues m 3).c)
    (hx : BandBounds (levels n)) (hy : BandBounds (levels m))
    (hs : 1475000 ≤ (levels n).a + (levels n).c) : n^1474 ≤ m^1000 := by
  have hd (p : ℕ) (hp : p ∈ indices 8) (h : n % p^3 = m % p^3) :
      commonPower n m p ∣ m-n := by
    apply (Nat.modEq_iff_dvd' hlt.le).mp
    change n % commonPower n m p = m % commonPower n m p
    rw [← Nat.mod_mod_of_dvd n (show commonPower n m p ∣ top n 9 p from
          pow_dvd_pow p (min_le_left _ _)),
        ← Nat.mod_mod_of_dvd m (show commonPower n m p ∣ top m 9 p from
          pow_dvd_pow p (min_le_right _ _)),
        growth_mod hij hj hbad hp, growth_mod hik hk hbad' hp, h]
  have cop : Nat.Coprime (commonPower n m 2) (commonPower n m 5) :=
    (by decide : Nat.Coprime 2 5).pow _ _
  have hu : commonPower n m 2 * commonPower n m 5 ≤ m :=
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (cop.mul_dvd_of_dvd_of_dvd
      (hd 2 (by decide) ha) (hd 5 (by decide) hc))).trans (Nat.sub_le _ _)
  by_contra! h
  have hm : 1 < m := by omega
  have hl (p : ℕ) (hp : 0 < p) := common_lower hp (Nat.zero_lt_of_lt hm) h.le le_rfl
  have hprod := Nat.mul_le_mul (hl 2 (by decide)) (hl 5 (by decide))
  rw [← pow_add, ← mul_pow] at hprod
  exact (Nat.pow_lt_pow_right hm (cross_sum hx hy hs)).not_ge
    (hprod.trans (Nat.pow_le_pow_left hu _))

end Erdos699.Peaks.Eight.ShortSpan
