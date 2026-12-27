module

public import Erdos699.EightHkPairParts
public import Erdos699.EightHkSample
import all Erdos699.EightHkSample
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Two active vertical lines

The order-zero pole contributes no residue. The two remaining jumps
have absolute values at most n and seven. Neither needs the third line.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Pair
open Polynomial Finset Nine FourPoint FourPoint.Vertical

set_option maxHeartbeats 3400000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

private theorem choose_one {n a b : ℕ} {v f g : ℂ} (ha : a ≤ 7) (hb : b ≤ 7)
    (he : 2*v = -((n-a:ℕ):ℂ) * f + (((n-a:ℕ):ℂ)-((n-b:ℕ):ℂ)) * g) :
    2 * ‖v‖ ≤ 3 * (n * ‖f‖) ∨ 2 * ‖v‖ ≤ 3 * (7 * ‖g‖) := by
  have hu := norm_add_le (-((n-a:ℕ):ℂ) * f) ((((n-a:ℕ):ℂ)-((n-b:ℕ):ℂ)) * g)
  rw [← he,norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_natCast] at hu
  norm_num at hu
  have hv := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).2 (Nat.sub_le n a))
    (norm_nonneg f)
  have hw := mul_le_mul_of_nonneg_right (diff_le (n:=n) ha hb) (norm_nonneg g)
  by_contra! h
  linarith only [hu,hv,hw,h.1,h.2,norm_nonneg v]

private theorem some_line_active {n : ℕ} {w : Quad} (hin : JointSlots.Input n w)
    (s : Fin 4 → ℂ) (hs : ∑ j, s j = 0) {t : Fin 3}
    (hzero : (t = 1 ∧ s 3 = 0) ∨ (t = 2 ∧ s 1 = 0)) :
    ∃ i : Fin 3, i ≠ 2 ∧ 2 * ‖∑ j, (target n w j:ℂ) * s j‖ ≤
      3 * (amplitudes n i * ‖balance s (![0,t,0] i)‖) := by
  have ha := hin.small.1
  have hb := hin.small.2.1
  have hd := hin.small.2.2.2
  rw [Fin.sum_univ_four] at hs
  rcases hzero with ⟨rfl,hz⟩|⟨rfl,hz⟩
  · have he : 2 * (∑ j, (target n w j:ℂ)*s j) =
        -((n-w.d:ℕ):ℂ) * balance s 0 +
          (((n-w.d:ℕ):ℂ)-((n-w.a:ℕ):ℂ)) * balance s 1 := by
      rw [hz,add_zero] at hs
      norm_num [balance,side,target,shifts,Arch.q,Arch.pole,Fin.sum_univ_four,hz]
      linear_combination ((n-w.a:ℕ):ℂ) * hs
    rcases choose_one hd ha he with h|h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
  · have he : 2 * (∑ j, (target n w j:ℂ)*s j) =
        -((n-w.a:ℕ):ℂ) * balance s 0 +
          (((n-w.a:ℕ):ℂ)-((n-w.b:ℕ):ℂ)) * balance s 2 := by
      rw [hz,add_zero] at hs
      norm_num [balance,side,target,shifts,Arch.q,Arch.pole,Fin.sum_univ_four,hz]
      linear_combination ((n-w.b:ℕ):ℂ) * hs
    rcases choose_one ha hb he with h|h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩

theorem sample_active {n k : ℕ} {w : Quad} (hin : JointSlots.Input n w)
    {q r : Fin 3 → ℝ} (hrpos : ∀ i, 0 < r i)
    (hne : ∀ (i : Fin 3) (j : Fin 4), q i ≠ Arch.pole j)
    {t : Fin 3} (hsign : ∀ i : Fin 3, i ≠ 2 → ∀ j : Fin 4,
      side (q i-Arch.pole j) = side (Arch.q (![0,t,0] i)-Arch.pole j))
    {m : Fin 4 → ℕ} (hm : 0 < m 0)
    (hzero : (t = 1 ∧ m 3 = 0) ∨ (t = 2 ∧ m 1 = 0))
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
  obtain ⟨R,hr,hs,hw,he⟩ := parts_active (Q:=Q) ht hm hp (by omega)
  have hz (j : Fin 4) (hj : m j = 0) : (R j).coeff (m j-1) = 0 := by
    rcases hr j with h|h
    · simp [h]
    · omega
  obtain ⟨i,hi2,hi⟩ := some_line_active (t:=t) hin (fun j => (R j).coeff (m j-1)) hs
    (hzero.imp (fun h => ⟨h.1,hz 3 h.2⟩) (fun h => ⟨h.1,hz 1 h.2⟩))
  have hl : Mass (fun y => ∑ j, (R j).eval (linePoint (q i) y) /
      (linePoint (q i) y - (Arch.pole j:ℂ))^(m j))
      (balance (fun j => (R j).coeff (m j-1)) (![0,t,0] i)) := by
    unfold balance
    apply Mass.sum
    intro j _
    rw [← hsign i hi2]
    rcases hr j with h|h
    · simpa [h] using (Vertical.pole (R:=0) (m:=1) (hne i j) (by simp))
    · exact Vertical.pole (hne i j) h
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

end Erdos699.Peaks.Eight.Hk.Pair
