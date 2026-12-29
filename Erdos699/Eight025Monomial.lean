module

public import Erdos699.Eight025SmallQuartic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# A degree-sensitive coefficient box for quartics

On the centered grid a monomial of degree d costs at most 2^(2d).
The sum of the fifteen exponents is 80. Varying the coefficient ranges
by degree leaves one bit of slack in the pigeonhole argument.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025.Box
open Finset
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def dx : Fin 15 → ℕ := ![0, 1,0, 2,1,0, 3,2,1,0, 4,3,2,1,0]
def dy : Fin 15 → ℕ := ![4, 3,3, 2,2,2, 1,1,1,1, 0,0,0,0,0]
def cost (i : Fin 15) := 2*(dx i+dy i)
def mono (X Y : ℤ) (i : Fin 15) : ℤ := X^(dx i)*Y^(dy i)
def pack (a : Fin 15 → ℤ) : Poly :=
  ⟨a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,a 8,a 9,a 10,a 11,a 12,a 13,a 14⟩

theorem cost_sum : ∑ i, cost i = 80 := by decide +kernel
theorem deg : ∀ i, dx i+dy i ≤ 4 := by decide +kernel
theorem cost_le : ∀ i, cost i ≤ 8 := by decide +kernel

theorem val_pack (a : Fin 15 → ℤ) (X Y : ℤ) :
    (pack a).val X Y = ∑ i, a i*mono X Y i := by
  simp [pack,Poly.val,mono,dx,dy,Fin.sum_univ_succ]
  ring

theorem pack_ne {a : Fin 15 → ℤ} (hn : ∃ i, a i ≠ 0) :
    pack a ≠ ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  obtain ⟨i,hi⟩ := hn
  intro h
  simp only [pack,Poly.mk.injEq] at h
  fin_cases i
  · exact hi (h.1)
  · exact hi (h.2.1)
  · exact hi (h.2.2.1)
  · exact hi (h.2.2.2.1)
  · exact hi (h.2.2.2.2.1)
  · exact hi (h.2.2.2.2.2.1)
  · exact hi (h.2.2.2.2.2.2.1)
  · exact hi (h.2.2.2.2.2.2.2.1)
  · exact hi (h.2.2.2.2.2.2.2.2.1)
  · exact hi (h.2.2.2.2.2.2.2.2.2.1)
  · exact hi (h.2.2.2.2.2.2.2.2.2.2.1)
  · exact hi (h.2.2.2.2.2.2.2.2.2.2.2.1)
  · exact hi (h.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · exact hi (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · exact hi (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

theorem mono_bound {X Y : ℤ} {M : ℕ} (hm : 1 ≤ M)
    (hx : X.natAbs ≤ 4*M) (hy : Y.natAbs ≤ 4*M) (i : Fin 15) :
    (mono X Y i).natAbs ≤ 2^(cost i)*M^4 := by
  rw [mono,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left hy _)).trans
  rw [← pow_add,mul_pow,cost,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (deg i))

theorem height {a : Fin 15 → ℤ} (hc : ∀ i, (a i).natAbs ≤ 2^(137-cost i))
    {X Y : ℤ} {M : ℕ} (hm : 1 ≤ M) (hx : X.natAbs ≤ 4*M) (hy : Y.natAbs ≤ 4*M) :
    ((pack a).val X Y).natAbs ≤ 2^141*M^4 := by
  rw [val_pack]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have hu (i : Fin 15) : (a i * mono X Y i).natAbs ≤ 2^137*M^4 := by
    rw [Int.natAbs_mul]
    apply (Nat.mul_le_mul (hc i) (mono_bound hm hx hy i)).trans
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel ((cost_le i).trans (by decide))]
  apply (sum_le_sum (s:=univ) (fun i _ => hu i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

end Erdos699.Peaks.Eight.Quartic025.Box
