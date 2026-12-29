module

public import Erdos699.EightJointColumns

/-!
# Transfer of a larger-sieve bound to the first half of a row
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm
open Finset SplitSieve

set_option Elab.async false

theorem half {n K : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, Fails n x)
    (h : ∀ U : Finset ℕ, (∀ x ∈ U, Allowed n x) → U.card ≤ 2*K+3) : S.card ≤ K := by
  rcases S.eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  obtain ⟨he,hs⟩ := expand_spec (hS x hx) hS
  have := h _ hs
  omega

end Erdos699.Peaks.Eight.JointForm
