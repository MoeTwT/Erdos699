module

public import Erdos699.JetLine
public import Erdos699.JetPlane

/-!
# A finite certificate of vanishing by successive forced lines

The incidence table and the list of lines are separate from the geometry.
Each accepted step removes a line whose assigned orders exceed the remaining
degree. Any list that reaches the constant case rules out a nonzero polynomial.
This argument is valid over finite fields, where the line incidences can be
different from those on the original integer grid.
-/

@[expose] public section
namespace Erdos699.JetCover.Forced
open Finset

set_option Elab.async false
set_option maxHeartbeats 1000000

variable {ι κ K : Type} [Fintype ι] [Field K]

def table (p : ι → Fin 2 → K) (hit : κ → ι → Bool) : Prop :=
  ∀ l : κ, ∃ (j k : Fin 2) (a b : K), j ≠ k ∧
    ∀ i, hit l i = true ↔ p i j = a * p i k + b

def passes (hit : κ → ι → Bool) : List κ → ℕ → (ι → ℕ) → Bool
  | [], _, _ => false
  | l :: ls, d, m =>
    decide (d < ∑ i, if hit l i then m i else 0) &&
      (decide (d = 0) || passes hit ls (d-1) (fun i => m i - if hit l i then 1 else 0))

/-- Soundness of the certificate. No distinctness of the lines is required. -/
theorem zero_of_passes {p : ι → Fin 2 → K} (hp : Function.Injective p)
    {hit : κ → ι → Bool} (ht : table p hit) {ls : List κ} {d : ℕ} {m : ι → ℕ}
    (hc : passes hit ls d m = true) {F : Plane K} (hd : F.totalDegree ≤ d)
    (hm : ∀ i, F ∈ pointIdeal (p i) ^ m i) : F = 0 := by
  classical
  induction ls generalizing d m F with
  | nil => simp [passes] at hc
  | cons l ls ih =>
    by_contra hF
    simp only [passes,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
    obtain ⟨j,k,a,b,hjk,hi⟩ := ht l
    let s := univ.filter (fun i => hit l i = true)
    have hinc (i) : i ∈ s ↔ p i j = a * p i k + b := by simp [s,hi]
    have hw : F.totalDegree < ∑ i ∈ s, m i := by
      unfold s
      rw [sum_filter]
      exact hd.trans_lt hc.1
    obtain ⟨G,_,hg,hdeg,hjet⟩ := remove_line j k hjk a b s p m hp.injOn hinc F hF hm hw
    rcases hc.2 with h0 | hnext
    · omega
    · refine hg (ih hnext (by omega) ?_)
      simpa only [s,mem_filter,mem_univ,true_and,pointIdeal] using hjet

end Erdos699.JetCover.Forced
