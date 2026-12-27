module

public import Erdos699.EightHkNumerator
public import Erdos699.EightFourVerticalSample
public import Erdos699.EightFourComplexTransfer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Vertical samples with three arbitrary offsets

The jump at the first gap has size at most n. The differences between
the three small offsets each have size at most seven.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk
open Polynomial Finset Nine FourPoint FourPoint.Vertical
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

/-- A placement-independent upper bound for the absolute jumps. -/
def amplitudes (n : ℕ) : Fin 3 → ℝ := ![n,7,7]

theorem amplitudes_pos {n : ℕ} (hn : 2 ≤ n) (i : Fin 3) : 0 < amplitudes n i := by
  fin_cases i <;> norm_num [amplitudes]
  omega

private theorem telescope (n : ℕ) (w : Quad) (s : Fin 4 → ℂ) (hs : ∑ j, s j = 0) :
    2 * (∑ j, (target n w j:ℂ) * s j) =
      -((n-w.d:ℕ):ℂ) * balance s 0 +
      (((n-w.d:ℕ):ℂ)-((n-w.a:ℕ):ℂ)) * balance s 1 +
      (((n-w.a:ℕ):ℂ)-((n-w.b:ℕ):ℂ)) * balance s 2 := by
  rw [Fin.sum_univ_four] at hs
  norm_num [balance,side,target,shifts,Arch.q,Arch.pole,Fin.sum_univ_four]
  linear_combination ((n-w.b:ℕ):ℂ) * hs

private theorem diff_le {n a b : ℕ} (ha : a ≤ 7) (hb : b ≤ 7) :
    ‖((n-a:ℕ):ℂ)-((n-b:ℕ):ℂ)‖ ≤ 7 := by
  rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show n-a ≤ 7 + (n-b) by omega)
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show n-b ≤ 7 + (n-a) by omega)

private theorem some_line {n : ℕ} {w : Quad} (hin : JointSlots.Input n w)
    (s : Fin 4 → ℂ) (hs : ∑ j, s j = 0) :
    ∃ i, 2 * ‖∑ j, (target n w j:ℂ) * s j‖ ≤ 3 * (amplitudes n i * ‖balance s i‖) := by
  have h := norm_add_le (-((n-w.d:ℕ):ℂ) * balance s 0 +
      (((n-w.d:ℕ):ℂ)-((n-w.a:ℕ):ℂ)) * balance s 1)
      ((((n-w.a:ℕ):ℂ)-((n-w.b:ℕ):ℂ)) * balance s 2)
  have hu := h.trans (add_le_add_left (norm_add_le _ _) _)
  rw [← telescope n w s hs,norm_mul,norm_mul,norm_mul,norm_mul,norm_neg,
    Complex.norm_natCast] at hu
  norm_num at hu
  have hd : w.d ≤ 7 := hin.small.2.2.2
  have ha : w.a ≤ 7 := hin.small.1
  have hb : w.b ≤ 7 := hin.small.2.1
  have hu₀ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.2 (Nat.sub_le n w.d))
    (norm_nonneg (balance s 0))
  have hu₁ := mul_le_mul_of_nonneg_right (diff_le (n:=n) hd ha) (norm_nonneg (balance s 1))
  have hu₂ := mul_le_mul_of_nonneg_right (diff_le (n:=n) ha hb) (norm_nonneg (balance s 2))
  by_contra! he
  have h₀ := he 0
  have h₁ := he 1
  have h₂ := he 2
  norm_num [amplitudes] at h₀ h₁ h₂
  linarith only [hu,h₀,h₁,h₂,hu₀,hu₁,hu₂]

/-- The three testing lines can be moved inside the same gaps. -/
theorem sample {n k : ℕ} {w : Quad} (hin : JointSlots.Input n w)
    {q r : Fin 3 → ℝ} (hrpos : ∀ i, 0 < r i)
    (hne : ∀ (i : Fin 3) (j : Fin 4), q i ≠ Arch.pole j)
    (hsign : ∀ (i : Fin 3) (j : Fin 4),
      side (q i-Arch.pole j) = side (Arch.q i-Arch.pole j))
    {m : Fin 4 → ℕ} (hm : ∀ i, 0 < m i)
    (hdeg : 2*k+1 < ∑ i, m i) {P : ℂ[X]}
    (hp : ∀ i, (X-C (Arch.pole i:ℂ))^(m i) ∣ P-C (target n w i:ℂ))
    (Q : ℂ[X]) (hd : Q.natDegree ≤ 2*k) :
    let D := denominator (fun i => (Arch.pole i:ℂ)) m
    ∃ i : Fin 3, ∃ y : ℝ, ‖((Q*P) %ₘ D).coeff (D.natDegree-1)‖ ≤
      ‖lineSample (q i) (r i) (amplitudes n i) Arch.pole m y *
        Q.eval (linePoint (q i) y)‖ := by
  have ht : Function.Injective (fun i => (Arch.pole i:ℂ)) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [Arch.pole] at h
  obtain ⟨R,hr,hs,hw,he⟩ := parts (Q:=Q) ht hm hp (by omega)
  obtain ⟨i,hi⟩ := some_line hin (fun j => (R j).coeff (m j-1)) hs
  have hl : Mass (fun y => ∑ j, (R j).eval (linePoint (q i) y) /
      (linePoint (q i) y - (Arch.pole j:ℂ))^(m j))
      (balance (fun j => (R j).coeff (m j-1)) i) := by
    unfold balance
    apply Mass.sum
    intro j _
    rw [← hsign]
    exact Vertical.pole (hne i j) (hr j)
  obtain ⟨y,hy⟩ := sample_of_mass hl (hrpos i)
  let z := linePoint (q i) y
  have hz (j : Fin 4) : z ≠ (Arch.pole j:ℂ) := by
    apply sub_ne_zero.mp
    unfold z; rw [line_sub]
    exact ray_ne (sub_ne_zero.mpr (hne i j)) _
  have hc := (amplitudes_pos (n:=n) (by have := hin.hn14; omega) i).le
  refine ⟨i,y,?_⟩
  rw [hw, weight_eq _ _ _ _ (hrpos i) hc,he z hz]
  have hu := mul_le_mul_of_nonneg_left hy hc
  dsimp only [z] at *
  linarith only [hi,hu]

theorem complex_contact {n : ℕ} {w : Quad} {m : Fin 4 → ℕ} {P : ℚ[X]}
    (hp : ∀ i, (X - C (poles i))^(m i) ∣ P - C (target n w i)) (i : Fin 4) :
    (X - C (Arch.pole i : ℂ))^(m i) ∣ P.map (Rat.castHom ℂ) - C (target n w i : ℂ) := by
  have h := Polynomial.map_dvd (Rat.castHom ℂ) (hp i)
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_sub, map_X, map_C, map_C,
    complex_pole] at h
  exact h

end Erdos699.Peaks.Eight.Hk
