module

public import OAI.NumberTheory.Beal.Cyclic.PrimeSum
public import OAI.NumberTheory.Beal.Cyclic.Local
import OAI.NumberTheory.Beal.Cyclic.Shape
import OAI.NumberTheory.Beal.Jets.Peel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Specializing the cyclic height bound to one integer and its inverse
-/

@[expose] public section
noncomputable section
namespace Erdos699.CyclicEight
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

private theorem hex_cost {R : Finset Qbar} (h : 0 < R.card) (hh : R.card ≤ 2) :
    Shape.hex.delta +
      max 0 (log ((Shape.hex.n : ℝ) * R.card / 2) + budget 3) ≤ 2 := by
  have hcard : (R.card : ℝ) ≤ 2 := by exact_mod_cast hh
  have hpos : (0:ℝ) < R.card := by exact_mod_cast h
  have hu : log ((Shape.hex.n : ℝ) * R.card / 2) ≤ log 3 := by
    norm_num only [Shape.n, Nat.cast_ofNat]
    exact log_le_log (by positivity) (by linarith)
  have hd : Shape.hex.delta ≤ 1 := by
    unfold Shape.delta
    norm_num [Shape.e, Real.log_sqrt]
    linarith [log_three_lt_d9]
  have hb : budget 3 + log 3 ≤ 1 := by
    norm_num [budget]
    linarith [log_three_lt_d9, log_two_gt_d9]
  have hm : max 0 (log ((Shape.hex.n : ℝ) * R.card / 2) + budget 3) ≤ 1 := max_le zero_le_one (by linarith)
  linarith only [hd,hm]

theorem frame (global : Global Shape.Local) {z : ℤ} (hz : 1 < z.natAbs)
    {A G : ℝ} {g : Nat.Primes → ℝ} (hs : HasPrimeSum g G)
    (hA : 9 ≤ A) (harch : log ((z.natAbs : ℝ) ^ ((2:ℝ)/3) + 1) ≤ A)
    (hl : ∀ p : Nat.Primes, Shape.Local .hex p 3 (z : PadicAlgCl p.val) (g p)) :
    G ≤ A + 2 := by
  classical
  obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
  let R : Finset Qbar := {(z : Qbar),(z : Qbar)⁻¹}
  have hc : R.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hr : 0 < R.card := Finset.card_pos.mpr ⟨(z : Qbar),by simp [R]⟩
  have hi : inverseStable w R := by
    intro t ht σ
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [R]
  have ha : ∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
    have a : (z : Qbar) ≠ 0 := by exact_mod_cast show z ≠ 0 by omega
    have b : (z : Qbar) ≠ 1 := by exact_mod_cast show z ≠ 1 by omega
    have c : (z : Qbar) ≠ -1 := by exact_mod_cast show z ≠ -1 by omega
    intro t ht
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨a,b,c⟩
    · refine ⟨inv_ne_zero a, fun h => b (inv_eq_one.mp h), fun h => c ?_⟩
      simpa using congrArg Inv.inv h
  rw [← hs.eq]
  refine (global Shape.hex w R (fun _ : Unit => (z : Qbar)) (fun _ => 1) 3 A g _
    hw hi ha (by simp [R]) (by norm_num) hs.fin HasPrimeSum.zero.fin ?_ ?_
    (by rwa [HasPrimeSum.zero.eq,add_zero])).trans ?_
  · intro _ σ
    simpa [Shape.n] using harch
  · intro p σ
    have v : padVal (z : PadicAlgCl p.val) = (padicValInt p.val z : ℝ) :=
      (JExact.intCast (p:=p.val) (by omega : z ≠ 0)).padVal
    have hpm : Shape.hex.padMin (σ (z : Qbar)) (σ 1) = 0 := by
      have v1 : padVal (1 : PadicAlgCl p.val) = 0 := by simp [padVal]
      rw [map_intCast, map_one, Shape.padMin, v, v1, min_eq_right (by positivity), mul_zero]
    refine ⟨fun _ => g p, fun _ => ⟨?_,hpm.le⟩,?_⟩
    · simpa only [map_intCast, map_one, div_one] using hl p
    · simp only [hpm, add_zero, Fintype.card_unit, Nat.cast_one, one_mul, Fintype.sum_unique, le_refl]
  · rw [add_assoc]
    exact add_le_add_right (hex_cost hr hc) _

end Erdos699.CyclicEight
