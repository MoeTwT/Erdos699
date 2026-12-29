module

public import Erdos699.EightBalanceTransfer
public import Erdos699.EightMultiPower
public import Erdos699.EightMorePoints
public import Erdos699.EightMoreSingle
public import Erdos699.EightWideLine
public import Erdos699.EightDoubleResidual
import all Erdos699.EightFiveSection

/-! # A prime equation from the balanced ten-degree system -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Balance
open MvPolynomial Finset ShortSpan Multi
open Solo (strongMarks strongCount)

set_option Elab.async false
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 1000000000

structure PrimeCurve (n j : ℕ) (F : Biv) (μ : GridPt → ℕ) : Prop where
  prime : Prime F
  lo : 6 ≤ F.totalDegree
  hi : F.totalDegree ≤ 10
  height : ∀ d, (F.coeff d).natAbs ≤ 2^4000
  root : eval ![(n:ℤ),(j:ℤ)] F = 0
  upper : ∀ p ∈ points n j, ∃ d ∈ (shiftAt (center p) F).support, d 0 + d 1 ≤ μ p
  lower : ∀ p ∈ points n j, ∀ d : Exp2, d 0 + d 1 < μ p → (shiftAt (center p) F).coeff d = 0
  pos : ∀ p ∈ points n j, 0 < μ p

variable {n j : ℕ}
variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad hr


omit hr in
theorem curve_of_root {F : Biv} (hf : F ≠ 0) (sf : Decic F)
    (hF : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hquint : ∀ P : Biv, P.totalDegree ≤ 5 → covers n j P → P = 0) :
    ∃ A μ, PrimeCurve n j A μ ∧ A.totalDegree ≤ F.totalDegree := by
  obtain ⟨A,ha,hdiv,hzero⟩ := prime_at_root _ hf hF
  have hx : covers n j A := by
    apply covers_of_root hij hj hbad hzero
    intro t ht s hs
    have hp (i : Fin 2) : (![(t:ℤ),(s:ℤ)] i).natAbs ≤ 10 := by
      rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl|rfl <;> simp <;> omega
    exact (factor_eval_le hf hdiv _ (decic_shift_height sf.1 sf.2 _ hp)).trans
      (Nat.pow_le_pow_right (by decide) (by decide))

  choose μ hm hv using fun p : GridPt => local_order ha.ne_zero (center p)
  refine ⟨A,μ,?_,totalDegree_le_of_dvd_of_isDomain hdiv hf⟩
  refine ⟨ha,?_,(totalDegree_le_of_dvd_of_isDomain hdiv hf).trans sf.1,
    decic_factor_height hf sf.1 sf.2 hdiv,hzero,fun p _ => hm p,fun p _ => hv p,?_⟩
  · by_contra! h
    exact ha.ne_zero (hquint A (Nat.le_of_lt_succ h) hx)
  intro p hp
  exact positive_order (hx p.1 (mem_points.mp hp).1 p.2 (mem_points.mp hp).2) (hm p)

theorem curve_exists (hcount : strongCount n j = 22)
    (hquint : ∀ P : Biv, P.totalDegree ≤ 5 → covers n j P → P = 0) :
    ∃ F μ, PrimeCurve n j F μ := by
  obtain ⟨F,hf,sf,hF⟩ := balanced_root hij hj hbad hr hcount
  obtain ⟨A,μ,c,_⟩ := curve_of_root hij hj hbad hf sf hF hquint
  exact ⟨A,μ,c⟩

end Erdos699.Peaks.Eight.Quint.Balance
