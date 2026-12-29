module

public import Erdos699.EightFiveDerivative
public import Erdos699.EightFiveMoments
public import Erdos699.EightFiveValues
import Mathlib.Tactic.Ring

/-!
# Interpolation at a multiple point of a vertical section

Divide in X by the monic polynomial with roots 3, 4, 6 and 7. The
quotient is affine in X and Y. Its Y coefficient is common to all
four rows. A table of six integer identities on each of the powers
1 through X⁵ gives the scaled quotient at the two anchor points and
at a zero with vanishing X derivative.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open Finset MvPolynomial

set_option Elab.async false
set_option maxHeartbeats 2000000

private structure Weights where
  derivative : ℤ
  point : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

private def weights : ℕ → Weights
  | 0 => ⟨0,20,280,-420,280,-120⟩
  | 1 => ⟨0,56,420,-560,336,-140⟩
  | 3 => ⟨-840,-1330,0,-1680,560,-210⟩
  | 4 => ⟨1680,-280,-840,0,840,-280⟩
  | 6 => ⟨-1680,-280,-280,840,0,-840⟩
  | 7 => ⟨840,-1330,-210,560,-1680,0⟩
  | _ => ⟨0,0,0,0,0,0⟩

/-- The quotient of X^i by W, scaled by 10080, for 0 ≤ i ≤ 5. -/
private def q (t i : ℕ) : ℤ :=
  if i = 4 then 10080 else if i = 5 then 10080*((t:ℤ)+20) else 0

private theorem certificate :
    ∀ t ∈ ({0,1,3,4,6,7} : Finset ℕ), ∀ i ∈ range 6,
      let w := weights t
      w.derivative * ((i:ℤ) * (t:ℤ)^(i-1)) + w.point * (t:ℤ)^i -
        (w.a * 3^i + w.b * 4^i + w.c * 6^i + w.d * 7^i) = q t i := by
  decide +kernel

private def quotient (F : Biv) (t : ℕ) (y : ℤ) : ℤ :=
  ∑ d ∈ F.support, F.coeff d * q t (d 0) * y^(d 1)

private def slope (F : Biv) : ℤ :=
  ∑ d ∈ F.support, if d 0 = 4 ∧ d 1 = 1 then F.coeff d * 10080 else 0

private theorem affine_quotient {F : Biv} (hF : F.totalDegree ≤ 5)
    (t : ℕ) (s u : ℤ) :
    quotient F t s - (t:ℤ)*quotient F 1 u + ((t:ℤ)-1)*quotient F 0 0 =
      (s-(t:ℤ)*u)*slope F := by
  simp only [quotient,slope,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have h := mem_indices.mp (support_le hF hd)
  by_cases h4 : d 0 = 4
  · rcases (show d 1 = 0 ∨ d 1 = 1 by omega) with h1|h1 <;> simp [q,h4,h1] <;> ring
  by_cases h5 : d 0 = 5
  · have h1 : d 1 = 0 := by omega
    simp [q,h5,h1]
    ring
  simp [q,h4,h5]

private theorem quotient_eval {F : Biv} (hF : F.totalDegree ≤ 5)
    {t : ℕ} (ht : t ∈ ({0,1,3,4,6,7} : Finset ℕ)) (s : ℤ) :
    let w := weights t
    w.derivative * (shiftAt ![(t:ℤ),s] F).coeff (expPair 1 0) +
      w.point * eval ![(t:ℤ),s] F -
        (w.a * eval ![3,s] F + w.b * eval ![4,s] F +
          w.c * eval ![6,s] F + w.d * eval ![7,s] F) = quotient F t s := by
  simp only [shift_x_sum,eval_xy_sum,quotient,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have h := mem_indices.mp (support_le hF hd)
  have he := certificate t ht (d 0) (mem_range.mpr (by omega))
  dsimp only at he
  rw [← he]
  ring

theorem root_interpolation {F : Biv} {K : ℤ} {A B C D : Roots} {u : ℕ}
    (hF : F.totalDegree ≤ 5)
    (ha : ∀ y : ℤ, eval ![3,y] F = K * A.val y)
    (hb : ∀ y : ℤ, eval ![4,y] F = K * B.val y)
    (hc : ∀ y : ℤ, eval ![6,y] F = K * C.val y)
    (hd : ∀ y : ℤ, eval ![7,y] F = K * D.val y)
    (hz : eval ![0,0] F = 0) (hu : eval ![1,(u:ℤ)] F = 0) :
    ∃ b : ℤ, ∀ t ∈ ({3,4,6,7} : Finset ℕ), ∀ s : ℕ,
      eval ![(t:ℤ),(s:ℤ)] F = 0 → (shiftAt ![(t:ℤ),(s:ℤ)] F).coeff (expPair 1 0) = 0 →
      K * (Vt A B C D t s - (t:ℤ)*V1 A B C D u + ((t:ℤ)-1)*V0 A B C D 0) +
        ((s:ℤ)-(t:ℤ)*u)*b = 0 := by
  have h0 : quotient F 0 0 = -(K * V0 A B C D 0) := by
    rw [← quotient_eval hF (by decide)]
    simp only [weights,Nat.cast_zero,hz,ha,hb,hc,hd,V0]
    ring
  have h1 : quotient F 1 u = -(K * V1 A B C D u) := by
    rw [← quotient_eval hF (by decide)]
    simp only [weights,Nat.cast_one,hu,ha,hb,hc,hd,V1]
    ring
  refine ⟨slope F,?_⟩
  intro t ht s hs hx
  have ht' : t ∈ ({0,1,3,4,6,7} : Finset ℕ) := mem_insert_of_mem (mem_insert_of_mem ht)
  have hq : quotient F t s = -(K * Vt A B C D t s) := by
    rw [← quotient_eval hF ht']
    simp only [hx,hs,ha,hb,hc,hd,mul_zero,zero_add]
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · simp only [weights,Vt,V3]; ring
    · simp only [weights,Vt,V4]; ring
    · simp only [weights,Vt,V6]; ring
    · simp only [weights,Vt,V7]; ring
  rw [← affine_quotient hF t s u,hq,h0,h1]
  ring

end Erdos699.Peaks.Eight.Quint
