module

public import Erdos699.EightGenusField
public import Erdos699.EightGeoIntegral
import all Erdos699.EightGeoIntegral

/-! # The genus inequality for an integral prime equation

The marked points and the one further point Q have integral coordinates.
There is no nonsingularity assumption at Q, and zero orders are allowed.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset JetCover
set_option Elab.async false
set_option maxHeartbeats 1600000

private theorem tri_pred (m : ℕ) : tri (m-1) = m*(m-1)/2 := by
  cases m with
  | zero => rfl
  | succ m => simp only [tri,Nat.succ_sub_one,Nat.mul_comm]

theorem genus_bound {F : Biv} {P : Finset GridPt} {μ : GridPt → ℕ} {Q : GridPt}
    (hf : Prime F) (hd : 2 ≤ F.totalDegree) (hq : Q ∉ P) (hz : eval (center Q) F = 0)
    (hm : ∀ p ∈ P, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0) :
    (∑ p ∈ P, μ p * (μ p-1) / 2) ≤ (F.totalDegree-1) * (F.totalDegree-2) / 2 := by
  let point (p : GridPt) := φ ∘ center p
  have hinj : Function.Injective point := by
    intro a b he
    apply Prod.ext
    · exact Nat.cast_injective (R:=ℤ) (injQ (congrFun he 0))
    · exact Nat.cast_injective (R:=ℤ) (injQ (congrFun he 1))
  have hzero : liftQ F ∈ pointIdeal (point Q) := by
    apply RingHom.mem_ker.mpr
    have he : eval (point Q) (liftQ F) = φ (eval (center Q) F) :=
      (eval_map φ _ _).trans (eval₂_comp φ (center Q) F).symm
    exact he.trans (by rw [hz,map_zero])
  have h := Intersection.genus (fun p : P => point p.val)
    (fun _ _ h => Subtype.ext (hinj h)) (fun p => μ p.val)
    (primeQ hf (by omega)) (by rw [degreeQ];exact hd)
    (fun p => orderQ (hm p.val p.property)) (q:=point Q)
    (fun p he => hq ((hinj he).symm ▸ p.property)) hzero
  rw [degreeQ,show F.totalDegree-2 = F.totalDegree-1-1 by omega] at h
  simp only [tri_pred] at h
  rw [← sum_attach]
  exact h

end Erdos699.Peaks.Eight.Quint.Geo
