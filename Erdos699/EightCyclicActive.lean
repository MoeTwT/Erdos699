module

public import Erdos699.EightCyclicScore
public import OAI.NumberTheory.Beal.Jets.Peel
import Mathlib.Tactic.Linarith

/-!
# Active local gains from integral congruences away from three
-/

@[expose] public section
namespace Erdos699.CyclicEight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem active_gain (p : Nat.Primes) (hp : p.val ≠ 3) (short : Bool) {z : ℤ}
    (hz : z - Shape.ε short ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (hd : p.val^k ∣ (z - Shape.ε short).natAbs) :
    Shape.Local .hex p 3 (z : PadicAlgCl p.val)
      ((if short then (2/3:ℝ) else 4/15) * ((k:ℝ)-1)) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hval : (k:ℝ) ≤ (padicValInt p.val (z - Shape.ε short) : ℝ) :=
    Nat.cast_le.mpr ((Nat.pow_dvd_iff_le_multiplicity p.property.ne_one
      (Int.natAbs_ne_zero.mpr hz)).mp hd)
  have hjet : JBound ((z : PadicAlgCl p.val) - Shape.ε short) k ((k:ℝ)-1) := by
    have h := (JExact.intCast (p:=p.val) hz).bound.mono hval (sub_le_sub hval (le_refl (1:ℝ)))
    simpa [Shape.ε, apply_ite (Int.cast : ℤ → PadicAlgCl p.val)] using h
  have hw : Shape.hex.wild p.val = 0 := by simp [Shape.wild,Shape.n,hp]
  have hv : Shape.hex.vd p.val = 0 := by simp [Shape.vd,hw]
  have hf : Shape.hex.vf p.val short = 0 := by simp [Shape.vf,hv]
  have hdepth : Shape.hex.depth p.val short k = (k:ℝ) := by simp [Shape.depth,hw,hv,hf]
  have hc := sub_nonneg.mpr hk'
  refine Shape.Local.active short ((k:ℝ)-1) ((k:ℝ)-1) hjet ?_ ?_ ?_ hc le_rfl ?_
  · rw [hv,hw,sub_zero]
    exact zero_lt_one.trans_le hk'
  · rw [hdepth]
    exact sub_le_self _ zero_le_one
  · rw [hdepth]
  · rw [hf,mul_zero,zero_add]
    cases short
    · exact long_score hc
    · exact short_score hc

end Erdos699.CyclicEight
