module

public import Erdos699.EightNeighborLocal
public import Erdos699.EightHkPairSample
import all Erdos699.EightHkPairSample
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sampling the rational minor at the two active jumps

The fourth node has order zero. Its prescribed value and position are
unrestricted. We sample first between zero and the lower pole, then
between the two positive poles, both in the original coordinates.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors
open Polynomial Finset FourPoint FourPoint.Vertical

set_option Elab.async false
set_option maxHeartbeats 3000000

def scaledPole (f : Frame) (i : Fin 4) : ℝ := (f.nodes i:ℝ)/512

def realPole (f : Frame) (i : Fin 4) : ℝ := 512 * scaledPole f i

variable {f : Frame}

theorem realPole_eq (f : Frame) (i : Fin 4) : realPole f i = f.nodes i := by
  rw [realPole,scaledPole,mul_div_cancel₀ _ (by norm_num)]

theorem complex_node (f : Frame) (i : Fin 4) :
    Rat.castHom ℂ (f.point i) = (realPole f i : ℂ) := by
  simp [Frame.point,realPole_eq]

theorem complex_minor {k : ℕ} (P : ℚ[X]) (m : Fin 4 → ℕ) (e : Fin k ↪ Fin (k+2)) :
    ((hankel (denominator (fun i => ((realPole f) i : ℂ)) m)
      (P.map (Rat.castHom ℂ)) k).submatrix id e).det =
        (((hankel (denominator f.point m) P k).submatrix id e).det : ℂ) := by
  have hd : (denominator f.point m).map (Rat.castHom ℂ) =
      denominator (fun i => ((realPole f) i : ℂ)) m := by
    simp only [denominator, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
      map_X, map_C, complex_node]
  have hh : (hankel (denominator f.point m) P k).map (Rat.castHom ℂ) =
      hankel (denominator (fun i => ((realPole f) i : ℂ)) m) (P.map (Rat.castHom ℂ)) k := by
    ext i j
    simp only [Matrix.map_apply, hankel, Matrix.of_apply, moment, degree_denominator]
    rw [← coeff_map, map_modByMonic _ (monic_denominator f.point m), Polynomial.map_mul,
      Polynomial.map_pow, map_X, hd]
  rw [← hh]
  exact (RingHom.map_det_submatrix (Rat.castHom ℂ) _ _ _).symm

private def bal (f : Frame) (q : ℝ) (s : Fin 4 → ℂ) := ∑ j, s j * side (q-(realPole f) j)

private theorem choose {n a b : ℕ} {c : Fin 4 → ℚ} {q : Fin 3 → ℝ}
    (ha : a ≤ 7) (hb : b ≤ 7) (hc₀ : c 0 = 0)
    (hc₁ : c 1 = ((n-a:ℕ):ℚ)) (hc₂ : c 2 = ((n-b:ℕ):ℚ))
    (hq₀ : 0 < q 0 ∧ q 0 < realPole f 1) (hq₁ : realPole f 1 < q 1 ∧ q 1 < realPole f 2)
    (s : Fin 4 → ℂ) (hs : ∑ j, s j = 0) (hz : s 3 = 0) :
    ∃ i : Fin 3, 2 * ‖∑ j, (c j:ℂ) * s j‖ ≤
      3 * (amplitudes n i * ‖bal f (q i) s‖) := by
  have hz₀ : realPole f 0 = 0 := by rw [realPole_eq, f.zero, Nat.cast_zero]
  have hlt : realPole f 1 < realPole f 2 := by
    rw [realPole_eq, realPole_eq, f.close]
    exact_mod_cast Nat.lt_succ_self _
  have h₀ : bal f (q 0) s = s 0 - s 1 - s 2 := by
    have h1 : ¬ realPole f 1 < q 0 := hq₀.2.not_gt
    have h2 : ¬ realPole f 2 < q 0 := (hq₀.2.trans hlt).not_gt
    simp [bal,Fin.sum_univ_four,hz,hz₀,side,hq₀.1,h1,h2]
    ring
  have h₁ : bal f (q 1) s = s 0 + s 1 - s 2 := by
    have h0 : 0 < q 1 := hq₀.1.trans (hq₀.2.trans hq₁.1)
    have h2 : ¬ realPole f 2 < q 1 := hq₁.2.not_gt
    simp [bal,Fin.sum_univ_four,hz,hz₀,side,h0,hq₁.1,h2]
    ring
  have he : 2 * (∑ j, (c j:ℂ)*s j) =
      -((n-a:ℕ):ℂ) * bal f (q 0) s +
        (((n-a:ℕ):ℂ)-((n-b:ℕ):ℂ)) * bal f (q 1) s := by
    rw [Fin.sum_univ_four,hc₀,hc₁,hc₂,hz,h₀,h₁]
    rw [Fin.sum_univ_four,hz,add_zero] at hs
    push_cast
    linear_combination ((n-b:ℕ):ℂ) * hs
  rcases Pair.choose_one ha hb he with h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩

theorem sample {n a b k : ℕ} {c : Fin 4 → ℚ} {q r : Fin 3 → ℝ}
    (hn : 2 ≤ n) (ha : a ≤ 7) (hb : b ≤ 7) (hc₀ : c 0 = 0)
    (hc₁ : c 1 = ((n-a:ℕ):ℚ)) (hc₂ : c 2 = ((n-b:ℕ):ℚ))
    (hq₀ : 0 < q 0 ∧ q 0 < realPole f 1) (hq₁ : realPole f 1 < q 1 ∧ q 1 < realPole f 2)
    (hrpos : ∀ i, 0 < r i) (hne : ∀ i j, q i ≠ (realPole f) j)
    {m : Fin 4 → ℕ} (hm : 0 < m 0) (hzero : m 3 = 0)
    (hdeg : 2*k+1 < ∑ i, m i) {P : ℚ[X]}
    (hp : ∀ i, (X-C (f.point i))^(m i) ∣ P-C (c i))
    (Q : ℂ[X]) (hd : Q.natDegree ≤ 2*k) :
    let D := denominator (fun i => ((realPole f) i:ℂ)) m
    ∃ i : Fin 3, ∃ y : ℝ, ‖((Q * P.map (Rat.castHom ℂ)) %ₘ D).coeff (D.natDegree-1)‖ ≤
      ‖lineSample (q i) (r i) (amplitudes n i) (realPole f) m y * Q.eval (linePoint (q i) y)‖ := by
  have ht : Function.Injective (fun i => ((realPole f) i:ℂ)) := by
    intro i j h
    change ((realPole f) i:ℂ) = ((realPole f) j:ℂ) at h
    rw [← complex_node,← complex_node] at h
    exact f.injective ((Rat.castHom ℂ).injective h)
  have hp' (i : Fin 4) :
      (X-C ((realPole f) i:ℂ))^(m i) ∣ P.map (Rat.castHom ℂ)-C (c i:ℂ) := by
    have h := Polynomial.map_dvd (Rat.castHom ℂ) (hp i)
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_sub, map_X, map_C, map_C,
      complex_node] at h
    exact h
  obtain ⟨R,hr,hs,hw,he⟩ := Pair.parts_active (Q:=Q) ht hm hp' (by omega)
  have hz : (R 3).coeff (m 3-1) = 0 := by
    rcases hr 3 with h|h
    · simp [h]
    · omega
  obtain ⟨i,hi⟩ := choose ha hb hc₀ hc₁ hc₂ hq₀ hq₁ (fun j => (R j).coeff (m j-1)) hs hz
  have hl : Mass (fun y => ∑ j, (R j).eval (linePoint (q i) y) /
      (linePoint (q i) y - ((realPole f) j:ℂ))^(m j))
      (bal f (q i) (fun j => (R j).coeff (m j-1))) := by
    unfold bal
    apply Mass.sum
    intro j _
    rcases hr j with h|h
    · simpa [h] using (Vertical.pole (R:=0) (m:=1) (hne i j) (by simp))
    · exact Vertical.pole (hne i j) h
  obtain ⟨y,hy⟩ := sample_of_mass hl (hrpos i)
  let z := linePoint (q i) y
  have hz' (j : Fin 4) : z ≠ ((realPole f) j:ℂ) := by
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

end Erdos699.Peaks.Eight.Hk.Neighbors
