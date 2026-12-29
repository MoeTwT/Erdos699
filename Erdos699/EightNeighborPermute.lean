module

public import Erdos699.EightHkPairBudget
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Perm.Basic

/-!
# Relabelling a good-prime estimate

The good-prime bound uses the multiset of four multiplicities only. This
allows different triples of poles to share a single factorial estimate.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors
open Nine FourPoint Finset
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem best_permute (m : Fin 4 → ℕ) (p k : ℕ) (e : Equiv.Perm (Fin 4)) :
    best (m ∘ e) p k ≤ best m p k := by
  unfold best
  refine Finset.sup_le fun J _ => ?_
  have he (i : Fin 4) : e i ∈ J.image e ↔ i ∈ J := by
    simp [Finset.mem_image]
  have hj : (∑ i ∈ J.image e, m i % p) = ∑ i ∈ J, (m ∘ e) i % p :=
    Finset.sum_image (f:=fun i => m i % p) e.injective.injOn
  have hl : (∑ i, (m i / p + if i ∈ J.image e then 0 else 1)) =
      ∑ i, ((m ∘ e) i / p + if i ∈ J then 0 else 1) := by
    rw [← Equiv.sum_comp e (fun i => m i / p + if i ∈ J.image e then 0 else 1)]
    simp only [Function.comp_apply, he]
  have hr : raw (m ∘ e) p k J = raw m p k (J.image e) := by
    unfold raw
    rw [hj,hl,← Equiv.sum_comp e m]
    rfl
  rw [hr]
  exact Finset.le_sup (f:=raw m p k) (Finset.mem_univ _)

theorem permute_rank {x y z a k r r' B : ℕ}
    (h : PairRank x y z a k r B) (hr : r ≤ r') :
    PairRank x z y a k r' B := by
  intro R A hR ha hw
  apply h (hr.trans hR) ha
  intro s hs
  refine le_trans (Finset.prod_le_prod (fun p hp => ?_)) (hw s hs)
  apply Nat.pow_le_pow_right (hs p hp).1.pos
  let e := Equiv.swap (1 : Fin 4) 2
  have he : ![x*R,y*R,z*R,a*R] = ![x*R,z*R,y*R,a*R] ∘ e := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact best_permute _ _ _ e

end Erdos699.Peaks.Eight.Hk.Neighbors
