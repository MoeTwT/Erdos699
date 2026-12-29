module

public import Erdos699.EightJetForced

/-!
# Forced line removal with a prescribed remainder

A certificate can stop at any smaller jet problem. This allows one to
change fields between two runs, or use a moment relation at a tight line.
-/

@[expose] public section
namespace Erdos699.JetCover.Forced
open Finset MvPolynomial

set_option Elab.async false
set_option maxHeartbeats 1400000

variable {ι κ K : Type} [Fintype ι] [Field K]

def reaches (hit : κ → ι → Bool) (e : ℕ) (n : ι → ℕ) : List κ → ℕ → (ι → ℕ) → Bool
  | [], d, m => decide (d ≤ e ∧ ∀ i, n i ≤ m i)
  | l :: ls, d, m =>
    decide (d < ∑ i, if hit l i then m i else 0) &&
      reaches hit e n ls (d-1) (fun i => m i - if hit l i then 1 else 0)

theorem residual {p : ι → Fin 2 → K} (hp : Function.Injective p)
    {hit : κ → ι → Bool} (ht : table p hit) {ls : List κ} {d e : ℕ} {m n : ι → ℕ}
    (hc : reaches hit e n ls d m = true) {F : Plane K} (hf : F ≠ 0)
    (hd : F.totalDegree ≤ d) (hm : ∀ i, F ∈ pointIdeal (p i) ^ m i) :
    ∃ G : Plane K, G ≠ 0 ∧ G.totalDegree ≤ e ∧ ∀ i, G ∈ pointIdeal (p i) ^ n i := by
  classical
  induction ls generalizing d m F with
  | nil =>
    simp only [reaches,decide_eq_true_eq] at hc
    exact ⟨F,hf,hd.trans hc.1,fun i => Ideal.pow_le_pow_right (hc.2 i) (hm i)⟩
  | cons l ls ih =>
    simp only [reaches,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨j,k,a,b,hjk,hi⟩ := ht l
    let s := univ.filter (fun i => hit l i = true)
    have hinc (i) : i ∈ s ↔ p i j = a * p i k + b := by simp [s,hi]
    have hw : F.totalDegree < ∑ i ∈ s, m i := by
      unfold s
      rw [sum_filter]
      exact hd.trans_lt hc.1
    obtain ⟨G,_,hg,hdeg,hjet⟩ := remove_line j k hjk a b s p m hp.injOn hinc F hf hm hw
    refine ih hc.2 hg (by omega) ?_
    simpa only [s,mem_filter,mem_univ,true_and,pointIdeal] using hjet

omit [Fintype ι] in
/-- A line may have been forced by a different argument than a strict
degree excess. The same incidence table still updates all orders. -/
theorem residual_of_factor {p : ι → Fin 2 → K} {m : ι → ℕ} {F : Plane K}
    {j k : Fin 2} (hjk : j ≠ k) {a b : K} (hline : graphLine j k a b ∣ F)
    {onLine : ι → Bool} (hinc : ∀ i, onLine i = true ↔ p i j = a * p i k + b)
    (hf : F ≠ 0) (hm : ∀ i, F ∈ pointIdeal (p i) ^ m i) :
    ∃ G : Plane K, G ≠ 0 ∧ F.totalDegree = G.totalDegree + 1 ∧
       ∀ i, G ∈ pointIdeal (p i) ^ (m i - if onLine i then 1 else 0) := by
  obtain ⟨G,hG⟩ := hline
  have hg : G ≠ 0 := fun he => hf (by rw [hG,he,mul_zero])
  refine ⟨G,hg,?_,?_⟩
  · rw [hG,totalDegree_mul_of_isDomain (graphLine_ne_zero j k hjk a b) hg,
      graphLine_degree _ _ hjk,Nat.add_comm]
  intro i
  have hi := hm i
  rw [hG] at hi
  by_cases h : onLine i = true
  · rw [ite_eq_left h]
    exact graphLine_cancel_on j k hjk a b _ ((hinc i).mp h) G _ hi
  · rw [ite_eq_right h,Nat.sub_zero]
    refine cancel_off _ _ _ ?_ _ hi
    simpa [graphLine,sub_eq_zero] using mt (hinc i).mpr h

end Erdos699.JetCover.Forced
