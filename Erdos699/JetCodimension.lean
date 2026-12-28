module

public import Mathlib

/-!
# Dimension bounds for interpolation with multiplicities

An injection taking one kernel into another bounds the number of independent
jet conditions. The linear algebra is independent of how the jets are computed.
-/

@[expose] public section
namespace Erdos699.JetCover

open Module

/-- If `i` embeds the kernel of `a` into the kernel of a surjection `j`, then
the difference between the numbers of conditions is at most the codimension
of the image of `i`. -/
theorem codim_le {K U V W Z : Type*} [Field K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    (j : V →ₗ[K] W) (i : U →ₗ[K] V) (a : U →ₗ[K] Z)
    (hj : Function.Surjective j) (hi : Function.Injective i)
    (h : ∀ x, a x = 0 → j (i x) = 0) :
    finrank K W + finrank K U ≤ finrank K V + finrank K Z := by
  let r : LinearMap.ker a →ₗ[K] LinearMap.ker j := i.restrict h
  have hr : Function.Injective r := by
    intro x y e
    exact Subtype.ext (hi (congrArg Subtype.val e))
  have hk := LinearMap.finrank_le_finrank_of_injective hr
  have hz := (LinearMap.range a).finrank_le
  have ha := a.finrank_range_add_finrank_ker
  have hv := j.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hj, finrank_top] at hv
  omega

/-- Exponent pairs of bivariate monomials of total degree less than `n`. -/
abbrev Cells (n : ℕ) := (i : Fin n) × Fin (n - i.val)

/-- Coefficients at one point, truncated at total degree `n`. -/
abbrev Layer (K : Type) (n : ℕ) := Cells n → K

/-- A family of jets with a separate truncation order at each point. -/
abbrev Bundle (K : Type) {ι : Type} (b : ι → ℕ) := (i : ι) → Layer K (b i)

theorem card_cells (n : ℕ) : Fintype.card (Cells n) = n * (n + 1) / 2 := by
  simp only [Cells, Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - i)]
  have h := Finset.sum_range_reflect (fun i => i) (n + 1)
  rw [Finset.sum_range_id, Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self,
    Nat.add_zero, Nat.mul_comm (n + 1)] at h
  exact h

theorem layer_dim (K : Type) [Field K] (n : ℕ) :
    finrank K (Layer K n) = n * (n + 1) / 2 := by
  exact (Module.finrank_pi K (ι := Cells n)).trans (card_cells n)

theorem bundle_dim (K : Type) [Field K] {ι : Type} [Fintype ι] (b : ι → ℕ) :
    finrank K (Bundle K b) = ∑ t, b t * (b t + 1) / 2 := by
  exact (Module.finrank_pi_fintype K (M := fun t => Layer K (b t))).trans
    (Finset.sum_congr rfl fun t _ => layer_dim K (b t))

/-- Compare independent jet conditions before and after lowering the degree
bound by `d` and the multiplicities by the pointwise amounts `m`. -/
theorem jet_count {K : Type} [Field K] {ι : Type} [Fintype ι] {N d : ℕ} (b m : ι → ℕ)
    (j : Layer K N →ₗ[K] Bundle K b) (i : Layer K (N - d) →ₗ[K] Layer K N)
    (a : Layer K (N - d) →ₗ[K] Bundle K (fun t => b t - m t))
    (hj : Function.Surjective j) (hi : Function.Injective i)
    (h : ∀ x, a x = 0 → j (i x) = 0) :
    (∑ t, b t * (b t + 1) / 2) + (N - d) * (N - d + 1) / 2 ≤
      N * (N + 1) / 2 + ∑ t, (b t - m t) * (b t - m t + 1) / 2 := by
  simpa only [bundle_dim, layer_dim] using codim_le j i a hj hi h

end Erdos699.JetCover
