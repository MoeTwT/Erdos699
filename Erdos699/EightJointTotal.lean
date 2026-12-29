module

public import Erdos699.EightJointCount
public import Erdos699.EightSplitTotal

/-!
# A simultaneous finite bound for all exceptional triples with i ≥ 7

Neither coordinate is truncated. The bound sums products of the two
profile-specific estimates, not products of their separate maxima.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm
open Finset Nine SplitSieve ProfileSpeed.Refined

set_option Elab.async false
set_option maxHeartbeats 1600000

theorem by_profile {n : ℕ} {S : Finset ℕ} (hS : ∀ j ∈ S, Fails n j) :
    S.card ≤ profileCap (pairedProfile (levels n)) := by
  rcases S.eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  have h := hS x hx
  exact half hS fun _ hu => column_profileCap h.1 h.2.1 h.2.2 hu

theorem count_triples {T : Finset (ℕ × ℕ × ℕ)} (hT : ∀ u ∈ T, exceptional u) :
    T.card ≤ 127283 := by
  let b := fun n => profileCap (pairedProfile (levels n))
  have sum := fiber_sum hT b (fun _ _ _ h => by_profile h)
  have hb := into_rows hT
  rw [← profile_total]
  exact sum.trans (Span.Jets.weighted profileCap b hb fun _ _ => le_rfl)

/-- The set itself is finite, so the natural cardinal bound is nonvacuous. -/
theorem all_triples :
    {u | exceptional u}.Finite ∧ {u | exceptional u}.ncard ≤ 127283 :=
  finite_bound _ _ fun _ h => count_triples h

end Erdos699.Peaks.Eight.JointForm
