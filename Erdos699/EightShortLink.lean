module

public import Erdos699.EightShortBand
public import Erdos699.EightShortExactPos
public import Erdos699.EightShortExactData
public import Erdos699.EightLowBudget
import all Erdos699.EightAdaptiveGap
import all Erdos699.EightShortBand

/-!
# Short spans in the placements 0612 and 0216

Four fixed polynomials have positive values at the smaller row. In each
of nine adjacent intervals for m^1000, the four common prime powers
would force that value to exceed its archimedean upper bound.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan
open Slots Nine Abs Polynomial Adaptive

set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000000000

private theorem scaled_factor {n m L p : ℕ} (K : ℕ → ℕ) (hn : 0 < n) (hp : 0 < p)
    (hlm : n^L ≤ m^1000) :
    n^min (1000*K p * low 9 1000000 n p) (L * low 9 1000000 m p) ≤
      (factor n m K p)^(1000000*1000) := by
  unfold Adaptive.factor
  rcases le_total (depth n 9 p * K p) (depth m 9 p) with w | w
  · rw [min_eq_left w, pow_mul p]
    refine (Nat.pow_le_pow_right hn (min_le_left _ _)).trans ?_
    rw [Nat.mul_comm (1000*K p), pow_mul]
    refine (Nat.pow_le_pow_left (low_pow _ _ _ hp) _).trans_eq ?_
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  · rw [min_eq_right w]
    refine (Nat.pow_le_pow_right hn (min_le_right _ _)).trans ?_
    rw [pow_mul n]
    refine (Nat.pow_le_pow_left hlm _).trans ?_
    rw [← pow_mul, Nat.mul_comm 1000, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (low_pow _ _ _ hp) _

theorem value_lower {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    {K : ℕ → ℕ} {L : ℕ} (hlm : n^L ≤ m^1000) {A B D : ℤ[X]}
    (hpos : 0 < (form A B D m).eval (n:ℤ))
    (hz : ∀ p ∈ indices 8, ∀ i < K p, jet (form A B D (m % p^3)) (n % p^3) i = 0) :
    n^(min (1000*K 2*(levels n).a) (L*(levels m).a) +
       min (1000*K 3*(levels n).b) (L*(levels m).b) +
       min (1000*K 5*(levels n).c) (L*(levels m).c) +
       min (1000*K 7*(levels n).d) (L*(levels m).d)) ≤
        ((form A B D m).eval (n:ℤ)).natAbs^(1000000*1000) := by
  have hfac (p : ℕ) (hp : p ∈ indices 8) :
      factor n m K p ∣ ((form A B D m).eval (n:ℤ)).natAbs := by
    rw [← taylor_coeff_zero]
    exact jet_factor (i:=0) (Nat.mod_le n (p^3)) (Nat.mod_le m (p^3))
      (abs_position hij hj hbad hp).2 (abs_position hik hk hbad' hp).2
      (by simpa only [Nat.add_zero] using hz p hp)
  have hprod := Nat.le_of_dvd (Int.natAbs_pos.mpr hpos.ne') (product_dvd hfac)
  have fh (p : ℕ) (hp : 0 < p) := scaled_factor K (by clear * - hij hj; omega : 0 < n) hp hlm
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (fh 2 (by decide)) (fh 3 (by decide))) (fh 5 (by decide))) (fh 7 (by decide))
  rw [← pow_add, ← pow_add, ← pow_add, ← mul_pow, ← mul_pow, ← mul_pow] at hh
  exact hh.trans (Nat.pow_le_pow_left hprod _)

def placement (w : Quad) : Prop := w = ⟨0,6,1,2⟩ ∨ w = ⟨0,2,1,6⟩

theorem exclude_values {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hx : BandBounds (levels n)) (hy : BandBounds (levels m))
    {K L R a b d : ℕ} (hlm : n^L ≤ m^1000) (hum : m^1000 ≤ n^R)
    (hc : a ≤ 25 ∧ b ≤ 25 ∧ d ≤ 25)
    (hv : lowCheck K L R a b d = true)
    {A B D : ℤ[X]} (hA : GoodPoly A a) (hB : GoodPoly B b) (hD : GoodPoly D d)
    (hz : ∀ p ∈ indices 8, ∀ i < K, jet (form A B D (m % p^3)) (n % p^3) i = 0) : False := by
  have hn := large hij hj hbad
  have ht := eval_height hn hum hc.1 hc.2.1 hc.2.2 (by decide : 2000 ≤ 1000000) hA hB hD
  have heval : 0 < (form A B D m).eval (n:ℤ) := by
    simp only [form, eval_add, eval_mul, eval_pow, eval_C]
    have hm := Int.natCast_nonneg m
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (hA.pos hn) (mul_nonneg hm (hB.pos hn).le))
      (mul_nonneg (sq_nonneg _) (hD.pos hn).le)
  refine ht.not_ge ((Nat.pow_le_pow_right (by clear * - hij hj; omega : 0 < n) (low_budget hx hy hv)).trans
    (value_lower hij hj hbad hik hk hbad' (K:=fun _ => K) hlm heval hz))

private theorem low_exclusion {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (heq : residues n 3 = residues m 3) (hw : placement (residues n 3))
    (hx : BandBounds (levels n)) (hy : BandBounds (levels m))
    {K L R a b d : ℕ} (hlm : n^L ≤ m^1000) (hum : m^1000 ≤ n^R)
    (hc : a ≤ 25 ∧ b ≤ 25 ∧ d ≤ 25)
    (data : ExactData K K a b d) (hv : lowCheck K L R a b d = true) : False := by
  obtain ⟨A,B,D,hA,hB,hD,hz⟩ := data
  refine exclude_values hij hj hbad hik hk hbad' hx hy hlm hum hc hv hA hB hD ?_
  intro p hp i hi
  have he : n % p^3 = m % p^3 := by
    rcases four_cases hp with rfl|rfl|rfl|rfl
    · exact congrArg Quad.a heq
    · exact congrArg Quad.b heq
    · exact congrArg Quad.c heq
    · exact congrArg Quad.d heq
  have hs : n % p^3 = 0 ∨ n % p^3 = 1 ∨ n % p^3 = 2 ∨ n % p^3 = 6 := by
    clear * - hw hp
    unfold placement residues at hw
    simp only [Quad.mk.injEq] at hw
    rcases four_cases hp with rfl|rfl|rfl|rfl <;> omega
  rw [← he]
  exact hz _ hs i (by simpa only [ite_self] using hi)

theorem unique_row {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (heq : residues n 3 = residues m 3) (hw : placement (residues n 3))
    (hx : BandBounds (levels n)) (hy : BandBounds (levels m))
    (hlt : n < m) : False := by
  have dense {x : Quad} (h : BandBounds x) : Dense x := by
    unfold BandBounds at h
    unfold Dense
    omega
  have lo := (separation hij hj hbad hik hk hbad' hlt heq (dense hx) (dense hy)).trans
    (Nat.pow_le_pow_left (Nat.sub_le m n) _)
  have top : m^1000 ≤ n^7000 := by
    rw [show 7000 = 7*1000 by decide, pow_mul]
    exact Nat.pow_le_pow_left (span_lt_seven hij hj hbad hik hk hbad' hx hy).le _
  rcases le_total (m^1000) (n^3020) with top0 | lo1
  · exact low_exclusion hij hj hbad hik hk hbad' heq hw hx hy lo top0
      (by decide) exact₁ (by decide +kernel)
  rcases le_total (m^1000) (n^3280) with top1 | lo2
  · exact low_exclusion hij hj hbad hik hk hbad' heq hw hx hy lo1 top1
      (by decide) exact₁ (by decide +kernel)
  rcases le_total (m^1000) (n^3375) with top2 | lo3
  · exact low_exclusion hij hj hbad hik hk hbad' heq hw hx hy lo2 top2
      (by decide) exact₁ (by decide +kernel)
  rcases le_total (m^1000) (n^3410) with top3 | lo4
  · exact low_exclusion hij hj hbad hik hk hbad' heq hw hx hy lo3 top3
      (by decide) exact₁ (by decide +kernel)
  rcases le_total (m^1000) (n^4000) with top4 | lo5
  · exact low_exclusion hij hj hbad hik hk hbad' heq hw hx hy lo4 top4
      (by decide) exact₂ (by decide +kernel)
  rcases le_total (m^1000) (n^4530) with top5 | lo6
  · exact low_exclusion hij hj hbad hik hk hbad' heq hw hx hy lo5 top5
      (by decide) exact₂ (by decide +kernel)
  rcases le_total (m^1000) (n^4700) with top6 | lo7
  · exact low_exclusion hij hj hbad hik hk hbad' heq hw hx hy lo6 top6
      (by decide) exact₂ (by decide +kernel)
  rcases le_total (m^1000) (n^6000) with top7 | lo8
  · exact low_exclusion hij hj hbad hik hk hbad' heq hw hx hy lo7 top7
      (by decide) exact₃ (by decide +kernel)
  exact low_exclusion hij hj hbad hik hk hbad' heq hw hx hy lo8 top
      (by decide) exact₄ (by decide +kernel)

end Erdos699.Peaks.Eight.ShortSpan
