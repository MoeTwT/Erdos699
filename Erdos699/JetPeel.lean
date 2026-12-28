module

public import Erdos699.JetLine
public import Erdos699.JetStrip
public import Erdos699.JetDegree

/-!
# Weighted degree bounds from a smaller interpolation problem

A line violating the restriction bound divides the polynomial. Remove one
copy and lower the requested orders only at incident points, stopping at
zero. Once every line bound holds, apply the interpolating residual weights.
The line budgets then restore the original weighted bound.
-/

@[expose] public section
namespace Erdos699.JetCover

set_option Elab.async false

/-- Interpolation for the residual weights, together with a finite line
certificate, bounds all assigned multiplicities of every nonzero curve. -/
theorem peel_bound {K ι κ : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (p : ι → Fin 2 → K) (hp : Function.Injective p)
    (D R : ℕ) (b r : ι → ℕ) (a : κ → ℕ) (M : κ → ι → ℕ)
    (hD : D = R + ∑ l, a l) (hb : ∀ i, b i ≤ r i + ∑ l, a l * M l i)
    (hL : ∀ l, (∑ i, b i * M l i) ≤ D)
    (hgeom : ∀ l : κ, ∃ (j k : Fin 2) (a b : K) (s : Finset ι), j ≠ k ∧
      (∀ i, i ∈ s ↔ p i j = a * p i k + b) ∧ (∀ i, M l i = if i ∈ s then 1 else 0))
    (hR : 0 < R) (h : Interpolates p r R)
    (f : Plane K) (hf : f ≠ 0) (m : ι → ℕ) (hm : ∀ i, f ∈ pointIdeal (p i) ^ m i) :
    (∑ i, b i * m i) ≤ D * f.totalDegree := by
  let A := {u : Plane K × (ι → ℕ) // u.1 ≠ 0 ∧ ∀ i, u.1 ∈ pointIdeal (p i) ^ u.2 i}
  refine strip_induction_le D R b r a M hD hb hL (fun u : A ↦ u.val.1.totalDegree)
    (fun u ↦ u.val.2) ?_ ?_ ⟨(f, m), hf, hm⟩
  · intro u
    exact degree_bound p r u.val.2 R hR h u.val.1 u.property.1 u.property.2
  · intro u
    by_cases hc : ∀ l, (∑ i, M l i * u.val.2 i) ≤ u.val.1.totalDegree
    · exact Or.inr hc
    obtain ⟨l, hl⟩ := not_forall.mp hc
    obtain ⟨j, k, c, e, s, hjk, hinc, he⟩ := hgeom l
    have heq : (∑ i, M l i * u.val.2 i) = ∑ i ∈ s, u.val.2 i := by
      simp [he, ite_mul]
    rw [heq] at hl
    obtain ⟨g, _, hg, hd, hgm⟩ := remove_line j k hjk c e s p u.val.2 hp.injOn hinc
      u.val.1 u.property.1 u.property.2 (lt_of_not_ge hl)
    let v : A := ⟨(g, fun i ↦ u.val.2 i - if i ∈ s then 1 else 0), hg, hgm⟩
    refine Or.inl ⟨v, l, hd, fun i ↦ ?_⟩
    change u.val.2 i ≤ (u.val.2 i - if i ∈ s then 1 else 0) + M l i
    rw [he]
    omega

end Erdos699.JetCover
