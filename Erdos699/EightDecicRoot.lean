module

public import Erdos699.EightJetCharge
public import Erdos699.EightDoubleBox
public import Erdos699.EightDoubleHeight
public import Erdos699.EightFullQuint
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The degree-ten system forced by a single candidate with twenty-one marks -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset Solo ShortSpan

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1000000000

theorem grid_value {G : Biv} {k H L : ℕ} (sg : G.totalDegree ≤ k)
    (bg : ∀ d, (G.coeff d).natAbs ≤ 2^H) (hc : (indices k).card ≤ 2^L)
    {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    (eval ![(n:ℤ),(j:ℤ)] G).natAbs ≤ 2^(L+H) * n^k := by
  conv_lhs => rw [as_sum G, map_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ G.support, (2^H * n^k : ℕ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm' := mem_indices.mp (support_le sg hm)
      rw [monomial_fin_two, map_mul, map_mul, eval_C, map_pow, map_pow, eval_X, eval_X,
        Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
      change (G.coeff m).natAbs * n^(m 0) * j^(m 1) ≤ _
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul (bg m) ?_
      refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _)).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right hn hm'
    _ = G.support.card * 2^H * n^k := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_assoc]
    _ ≤ 2^(L+H) * n^k := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((card_le_card (support_le sg)).trans hc))

def Decic (F : Biv) : Prop :=
  F.totalDegree ≤ 10 ∧ ∀ d, (F.coeff d).natAbs ≤ 2^3000

variable {n j : ℕ}
variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include hij hj hbad

theorem decic_zero {F : Biv} (sf : Decic F) (hz : jets n j 2 F) :
    eval ![(n:ℤ),(j:ℤ)] F = 0 := by
  apply jets_force hij hj hbad (by decide : 0 < 2) hz
  refine (grid_value sf.1 sf.2 (L:=7) (by rw [indices_card]; decide +kernel)
    (by omega : 0 < n) (by omega : j ≤ n)).trans ?_
  rw [mul_pow,← pow_mul,← pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide))

variable (hcount : strongCount n j ≤ 21)
include hcount

theorem decic_avoiding {T : Finset Exp2} (ht : T.card ≤ 2) :
    ∃ F : Biv, F ≠ 0 ∧ Decic F ∧ (∀ d ∈ T, F.coeff d = 0) ∧
      jets n j 2 F ∧ eval ![(n:ℤ),(j:ℤ)] F = 0 := by
  obtain ⟨F,hf,hd,hb,ho,hz⟩ := double_exists ((points_card n j).trans_le hcount)
    (point_bounds hij hj hbad) ht
  have hh : jets n j 2 F :=
    fun t ht s hs => hz (t,s) (mem_points.mpr ⟨ht,hs⟩)
  exact ⟨F,hf,⟨hd,hb⟩,ho,hh,decic_zero hij hj hbad ⟨hd,hb⟩ hh⟩

theorem decic_prime (hr : Three.placement (residues n 3)) :
    ∃ A : Biv, Prime A ∧ 6 ≤ A.totalDegree ∧ A.totalDegree ≤ 10 ∧
      (∀ d, (A.coeff d).natAbs ≤ 2^4000) ∧ covers n j A ∧
      eval ![(n:ℤ),(j:ℤ)] A = 0 := by
  obtain ⟨F,hf,sf,_,_,hF⟩ := decic_avoiding hij hj hbad hcount (T:=∅) (by simp)
  obtain ⟨A,ha,hdiv,hzero⟩ := prime_at_root _ hf hF
  have hx : covers n j A := by
    apply covers_of_root hij hj hbad hzero
    intro t ht s hs
    have hp (i : Fin 2) : (![(t:ℤ),(s:ℤ)] i).natAbs ≤ 10 := by
      rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl|rfl <;> simp <;> omega
    exact (factor_eval_le hf hdiv _ (decic_shift_height sf.1 sf.2 _ hp)).trans
      (Nat.pow_le_pow_right (by decide) (by decide))
  refine ⟨A,ha,?_,(totalDegree_le_of_dvd_of_isDomain hdiv hf).trans sf.1,
    decic_factor_height hf sf.1 sf.2 hdiv,hx,hzero⟩
  by_contra! h
  exact ha.ne_zero (quintic_interpolation hij hj hbad hr hcount (Nat.le_of_lt_succ h) hx)

end Erdos699.Peaks.Eight.Quint
