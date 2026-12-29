module

public import Erdos699.EightSoloCurveRows
public import Erdos699.EightSoloInfinity

/-!
# Recovering a small quartic from one of arbitrary height

When a nonzero quartic with no Y⁴ term vanishes on a set of grid
points, thirteen of those points suffice to impose all the conditions.
Hence the uniform small-height interpolation theorem still applies.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025.Box
open Finset

set_option Elab.async false
set_option maxHeartbeats 1200000

private def coords (P : Poly) : Fin 15 → ℤ :=
  ![P.k,P.p,P.q,P.r,P.s,P.u,P.v,P.w,P.x,P.y,P.a,P.b,P.c,P.d,P.e]

private def cols := (univ : Finset (Fin 15)).erase 0

private theorem evaluation (P : Poly) (hk : P.k = 0) (x y : ℤ) :
    ∑ i ∈ cols, mono x y i * coords P i = P.val x y := by
  have h : pack (coords P) = P := rfl
  have h' := val_pack (coords P) x y
  rw [h,← add_sum_erase _ _ (mem_univ (0 : Fin 15))] at h'
  have h0 : coords P 0 = 0 := hk
  rw [h0,zero_mul,zero_add] at h'
  exact (sum_congr rfl fun i _ => mul_comm _ _).trans h'.symm

theorem shrink (S : Finset (ℕ × ℕ)) (hs : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (P : Poly) (hne : ∃ X Y : ℤ, P.val X Y ≠ 0) (hk : P.k = 0)
    (hz : ∀ p ∈ S, P.val p.1 p.2 = 0) :
    ∃ Q : Poly, Q.k = 0 ∧ (∃ X Y : ℤ, Q.val X Y ≠ 0) ∧ (∀ p ∈ S, Q.val p.1 p.2 = 0) ∧
      (∀ n j : ℕ, 8 ≤ n → j ≤ n → (Q.val n j).natAbs ≤ 2^145*n^4) ∧
      (∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (Q.val t s).natAbs ≤ 2^145) := by
  have hc : ∃ i ∈ cols, coords P i ≠ 0 := by
    obtain ⟨X,Y,hxy⟩ := hne
    by_contra! h
    apply hxy
    rw [← evaluation P hk]
    exact sum_eq_zero fun i hi => by rw [h i hi,mul_zero]
  let W := fun p : ℕ × ℕ => mono p.1 p.2
  obtain ⟨T,ht,hsize,hrows⟩ := select_fewer S cols W (coords P) hc
    (fun p hp => (evaluation P hk p.1 p.2).trans (hz p hp))
  have hc13 : T.card ≤ 13 := hsize.trans (by decide +kernel)
  obtain ⟨Q,hkQ,hQ,hzQ,hb,hl⟩ := thirteen_vertical hc13 (fun p hp => hs p (ht hp))
  refine ⟨Q,hkQ,hQ,?_,hb,hl⟩
  intro p hp
  rw [← evaluation Q hkQ]
  exact hrows (coords Q) (fun q hq => (evaluation Q hkQ q.1 q.2).trans (hzQ q hq)) p hp

end Erdos699.Peaks.Eight.Quartic025.Box
