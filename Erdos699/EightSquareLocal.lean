module

public import Erdos699.EightCyclicFrame
public import Erdos699.EightCyclicScore
public import OAI.NumberTheory.Beal.Jets.Peel
import Mathlib.Tactic

/-!
# Local gains at both ends and inside a three-term progression

At the prime three the depth in flag coordinates loses at most three.
A square dividing the middle term reduces the loss even at primes which
are not among the four small primes.
-/

@[expose] public section
noncomputable section
namespace Erdos699.CyclicEight.Squares
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

set_option maxHeartbeats 750000

def rate (short : Bool) : ℝ := if short then 2/3 else 4/15

theorem signal (p : Nat.Primes) (short : Bool) {z : ℤ}
    (hz : z - Shape.ε short ≠ 0) {k : ℕ} (hd : p.val^k ∣ (z - Shape.ε short).natAbs)
    {w : ℝ} (hw : 0 ≤ w)
    (hk : p.val ≠ 3 → w + 1 ≤ k) (hwild : p.val = 3 → w + 3 ≤ k) :
    Shape.Local .hex p 3 (z : PadicAlgCl p.val) (rate short * w) := by
  have hval : (k:ℝ) ≤ (padicValInt p.val (z - Shape.ε short) : ℝ) :=
    Nat.cast_le.mpr ((Nat.pow_dvd_iff_le_multiplicity p.property.ne_one
      (Int.natAbs_ne_zero.mpr hz)).mp hd)
  have hjet : JBound ((z : PadicAlgCl p.val) - Shape.ε short) k ((k:ℝ)-1) := by
    have h := (JExact.intCast (p:=p.val) hz).bound.mono hval (sub_le_sub hval (le_refl (1:ℝ)))
    simpa [Shape.ε, apply_ite (Int.cast : ℤ → PadicAlgCl p.val)] using h
  have hdepth : w + 1 ≤ Shape.hex.depth p.val short k := by
    by_cases hp : p.val = 3
    · have hb := hwild hp
      cases short <;> norm_num [Shape.depth, Shape.vf, Shape.vd, Shape.wild, Shape.n, hp] <;>
        linarith only [hb]
    · cases short <;> simpa [Shape.depth, Shape.vf, Shape.vd, Shape.wild, Shape.n, hp] using hk hp
  refine Shape.Local.active short w w hjet ?_ (by linarith only [hdepth])
    (by linarith only [hdepth]) hw le_rfl ?_
  · by_cases hp : p.val = 3
    · norm_num [Shape.vd,Shape.wild,Shape.n,hp]
      linarith only [hw,hwild hp]
    · norm_num [Shape.vd,Shape.wild,Shape.n,hp]
      have hpos : (0:ℝ) < k := by linarith only [hw,hk hp]
      exact_mod_cast hpos
  · have hf : 0 ≤ Shape.hex.vf p.val short := by
      cases short <;> simp [Shape.vf, Shape.vd, Shape.wild]
      split <;> norm_num
    have hs : rate short * w ≤ Shape.score 3 (Shape.hex.weightLog short) w w := by
      cases short
      · exact long_score hw
      · exact short_score hw
    exact hs.trans (le_add_of_nonneg_left (by positivity))

theorem middle (p : Nat.Primes) (hp : p.val ≠ 3) {z : ℤ} (hz : z ≠ 0)
    {d v : ℕ} (hd : d = 0 ∨ 3 ≤ d) (hm : d + 2*v ≤ z.natAbs.factorization p.val) :
    Shape.Local .hex p 3 (z : PadicAlgCl p.val)
      ((v:ℝ) + (2/3:ℝ) * ((d:ℝ) - z.natAbs.factorization p.val)) := by
  have hj : JExact (z : PadicAlgCl p.val) (z.natAbs.factorization p.val)
      ((z.natAbs.factorization p.val : ℝ) - 1) := by
    rw [Nat.factorization_def _ p.property]
    exact .intCast hz
  by_cases he : z.natAbs.factorization p.val = 0
  · have hu : JExact (z : PadicAlgCl p.val) 0 (0-0) := by
      simpa only [he, Nat.cast_zero, sub_zero] using (JBound.intCast z).exact hj.val
    apply Shape.Local.inactive hu (by norm_num)
    norm_num [Shape.vd, Shape.wild, Shape.n, hp, he, show v = 0 by omega,
      show d = 0 by omega]
  have hle : (d:ℝ) + 2*v ≤ z.natAbs.factorization p.val := by exact_mod_cast hm
  have hcost : (3:ℝ) + 2*d + 3*v ≤ 3 * z.natAbs.factorization p.val := by
    exact_mod_cast show 3 + 2*d + 3*v ≤ 3 * z.natAbs.factorization p.val by omega
  apply Shape.Local.inactive hj (by norm_num)
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  norm_num [Shape.vd, Shape.wild, Shape.n, hp]
  constructor
  · linarith only [hle, Nat.cast_nonneg (α:=ℝ) v]
  · linarith only [hcost]

end Erdos699.CyclicEight.Squares
