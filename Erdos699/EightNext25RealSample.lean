module

public import Erdos699.EightNext25Three
public import Erdos699.EightHkPairSample
import all Erdos699.EightHkPairSample
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sampling the rational minor at the two active jumps

The last node lies between zero and 125, but has order zero. Its prescribed
value is unrestricted. The first two lines cross the gaps (0,120) and
(125,128). The original coordinates are used through the sampling step.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25
open Polynomial Finset FourPoint FourPoint.Vertical

set_option Elab.async false
set_option maxHeartbeats 3000000

def pole25 : Fin 4 → ℝ := ![0,125/16,8,15/2]
def real25 (i : Fin 4) : ℝ := 16 * pole25 i

theorem complex_node25 (i : Fin 4) : Rat.castHom ℂ (t25 i) = (real25 i : ℂ) := by
  fin_cases i <;> norm_num [t25,real25,pole25]

theorem complex_minor25 {k : ℕ} (P : ℚ[X]) (m : Fin 4 → ℕ) (e : Fin k ↪ Fin (k+2)) :
    ((hankel (denominator (fun i => (real25 i : ℂ)) m)
      (P.map (Rat.castHom ℂ)) k).submatrix id e).det =
        (((hankel (denominator t25 m) P k).submatrix id e).det : ℂ) := by
  have hd : (denominator t25 m).map (Rat.castHom ℂ) =
      denominator (fun i => (real25 i : ℂ)) m := by
    simp only [denominator, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
      map_X, map_C, complex_node25]
  have hh : (hankel (denominator t25 m) P k).map (Rat.castHom ℂ) =
      hankel (denominator (fun i => (real25 i : ℂ)) m) (P.map (Rat.castHom ℂ)) k := by
    ext i j
    simp only [Matrix.map_apply, hankel, Matrix.of_apply, moment, degree_denominator]
    rw [← coeff_map, map_modByMonic _ (monic_denominator t25 m), Polynomial.map_mul,
      Polynomial.map_pow, map_X, hd]
  rw [← hh]
  exact (RingHom.map_det_submatrix (Rat.castHom ℂ) _ _ _).symm

private def bal25 (q : ℝ) (s : Fin 4 → ℂ) := ∑ j, s j * side (q-real25 j)

private theorem choose25 {n a b : ℕ} {c : Fin 4 → ℚ} {q : Fin 3 → ℝ}
    (ha : a ≤ 7) (hb : b ≤ 7) (hc₀ : c 0 = 0)
    (hc₁ : c 1 = ((n-a:ℕ):ℚ)) (hc₂ : c 2 = ((n-b:ℕ):ℚ))
    (hq₀ : 0 < q 0 ∧ q 0 < 120) (hq₁ : 125 < q 1 ∧ q 1 < 128)
    (s : Fin 4 → ℂ) (hs : ∑ j, s j = 0) (hz : s 3 = 0) :
    ∃ i : Fin 3, 2 * ‖∑ j, (c j:ℂ) * s j‖ ≤
      3 * (amplitudes n i * ‖bal25 (q i) s‖) := by
  have h₀ : bal25 (q 0) s = s 0 - s 1 - s 2 := by
    have h1 : ¬ 125 < q 0 := by linarith only [hq₀.2]
    have h2 : ¬ 128 < q 0 := by linarith only [hq₀.2]
    norm_num [bal25,Fin.sum_univ_four,real25,pole25,hz,side,hq₀.1,h1,h2]
    ring
  have h₁ : bal25 (q 1) s = s 0 + s 1 - s 2 := by
    have h0 : 0 < q 1 := by linarith only [hq₁.1]
    have h1 : 125 < q 1 := by linarith only [hq₁.1]
    have h2 : ¬ 128 < q 1 := by linarith only [hq₁.2]
    norm_num [bal25,Fin.sum_univ_four,real25,pole25,hz,side,h0,h1,h2]
    ring
  have he : 2 * (∑ j, (c j:ℂ)*s j) =
      -((n-a:ℕ):ℂ) * bal25 (q 0) s +
        (((n-a:ℕ):ℂ)-((n-b:ℕ):ℂ)) * bal25 (q 1) s := by
    rw [Fin.sum_univ_four,hc₀,hc₁,hc₂,hz,h₀,h₁]
    rw [Fin.sum_univ_four,hz,add_zero] at hs
    push_cast
    linear_combination ((n-b:ℕ):ℂ) * hs
  rcases Pair.choose_one ha hb he with h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩

theorem sample25 {n a b k : ℕ} {c : Fin 4 → ℚ} {q r : Fin 3 → ℝ}
    (hn : 2 ≤ n) (ha : a ≤ 7) (hb : b ≤ 7) (hc₀ : c 0 = 0)
    (hc₁ : c 1 = ((n-a:ℕ):ℚ)) (hc₂ : c 2 = ((n-b:ℕ):ℚ))
    (hq₀ : 0 < q 0 ∧ q 0 < 120) (hq₁ : 125 < q 1 ∧ q 1 < 128)
    (hrpos : ∀ i, 0 < r i) (hne : ∀ i j, q i ≠ real25 j)
    {m : Fin 4 → ℕ} (hm : 0 < m 0) (hzero : m 3 = 0)
    (hdeg : 2*k+1 < ∑ i, m i) {P : ℚ[X]}
    (hp : ∀ i, (X-C (t25 i))^(m i) ∣ P-C (c i))
    (Q : ℂ[X]) (hd : Q.natDegree ≤ 2*k) :
    let D := denominator (fun i => (real25 i:ℂ)) m
    ∃ i : Fin 3, ∃ y : ℝ, ‖((Q * P.map (Rat.castHom ℂ)) %ₘ D).coeff (D.natDegree-1)‖ ≤
      ‖lineSample (q i) (r i) (amplitudes n i) real25 m y * Q.eval (linePoint (q i) y)‖ := by
  have ht : Function.Injective (fun i => (real25 i:ℂ)) := by
    intro i j h
    change (real25 i:ℂ) = (real25 j:ℂ) at h
    rw [← complex_node25,← complex_node25] at h
    exact t25_injective ((Rat.castHom ℂ).injective h)
  have hp' (i : Fin 4) :
      (X-C (real25 i:ℂ))^(m i) ∣ P.map (Rat.castHom ℂ)-C (c i:ℂ) := by
    have h := Polynomial.map_dvd (Rat.castHom ℂ) (hp i)
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_sub, map_X, map_C, map_C,
      complex_node25] at h
    exact h
  obtain ⟨R,hr,hs,hw,he⟩ := Pair.parts_active (Q:=Q) ht hm hp' (by omega)
  have hz : (R 3).coeff (m 3-1) = 0 := by
    rcases hr 3 with h|h
    · simp [h]
    · omega
  obtain ⟨i,hi⟩ := choose25 ha hb hc₀ hc₁ hc₂ hq₀ hq₁ (fun j => (R j).coeff (m j-1)) hs hz
  have hl : Mass (fun y => ∑ j, (R j).eval (linePoint (q i) y) /
      (linePoint (q i) y - (real25 j:ℂ))^(m j))
      (bal25 (q i) (fun j => (R j).coeff (m j-1))) := by
    unfold bal25
    apply Mass.sum
    intro j _
    rcases hr j with h|h
    · simpa [h] using (Vertical.pole (R:=0) (m:=1) (hne i j) (by simp))
    · exact Vertical.pole (hne i j) h
  obtain ⟨y,hy⟩ := sample_of_mass hl (hrpos i)
  let z := linePoint (q i) y
  have hz' (j : Fin 4) : z ≠ (real25 j:ℂ) := by
    apply sub_ne_zero.mp
    unfold z
    rw [line_sub]
    exact ray_ne (sub_ne_zero.mpr (hne i j)) _
  have hc := (amplitudes_pos hn i).le
  refine ⟨i,y,?_⟩
  rw [hw,weight_eq _ _ _ _ (hrpos i) hc,he z hz']
  have hu := mul_le_mul_of_nonneg_left hy hc
  dsimp only [z] at *
  linarith only [hi,hu]

end Erdos699.Peaks.Eight.Hk.Next25
