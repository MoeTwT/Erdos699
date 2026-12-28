module

public import Erdos699.JetPeel
public import Erdos699.JetDiagonal

/-!
# Weighted degree bounds from lines alone

With zero residual budget the line inequalities suffice. The proof uses
degree descent directly, so it does not require an interpolation map, even
for the empty system of conditions. The grid specialization combines the
point weights into eight row weights at a common integer scale.
-/

@[expose] public section
namespace Erdos699.JetCover

set_option Elab.async false

/-- A line cover satisfying its own incidence bounds controls every nonzero
polynomial and every choice of lower bounds on its point multiplicities. -/
theorem pure_bound {K ι κ : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (p : ι → Fin 2 → K) (hp : Function.Injective p)
    (D : ℕ) (b : ι → ℕ) (a : κ → ℕ) (M : κ → ι → ℕ)
    (hD : D = ∑ l, a l) (hb : ∀ i, b i ≤ ∑ l, a l * M l i)
    (hL : ∀ l, (∑ i, b i * M l i) ≤ D)
    (hgeom : ∀ l : κ, ∃ (j k : Fin 2) (a b : K) (s : Finset ι), j ≠ k ∧
      (∀ i, i ∈ s ↔ p i j = a * p i k + b) ∧ (∀ i, M l i = if i ∈ s then 1 else 0))
    (f : Plane K) (hf : f ≠ 0) (m : ι → ℕ) (hm : ∀ i, f ∈ pointIdeal (p i) ^ m i) :
    (∑ i, b i * m i) ≤ D * f.totalDegree := by
  let A := {u : Plane K × (ι → ℕ) // u.1 ≠ 0 ∧ ∀ i, u.1 ∈ pointIdeal (p i) ^ u.2 i}
  refine strip_induction_le D 0 b (fun _ ↦ 0) a M (by simpa only [zero_add] using hD)
    (by simpa only [zero_add] using hb) hL (fun u : A ↦ u.val.1.totalDegree)
    (fun u ↦ u.val.2) (by simp) ?_ ⟨(f, m), hf, hm⟩
  intro u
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

namespace Grid

/-- A certificate on the thirteen specified grid lines gives a scaled row
inequality for the triangular grid in characteristic zero. -/
theorem pure_rows {K : Type} [Field K] [CharZero K] (D k : ℕ) (b : Fin 36 → ℕ)
    (a : Fin 13 → ℕ) (q : Fin 8 → ℕ) (hD : D = ∑ l, a l)
    (hb : ∀ i, b i ≤ ∑ l, a l * hit13 l i)
    (hL : ∀ l, (∑ i, b i * hit13 l i) ≤ D)
    (hq : ∀ t, q t * k ≤ ∑ i with row i = t, b i)
    (f : Plane K) (hf : f ≠ 0) (m : Fin 8 → ℕ)
    (hm : ∀ i, f ∈ pointIdeal (points K i) ^ m (row i)) :
    (∑ t, q t * m t) * k ≤ D * f.totalDegree := by
  have h := pure_bound (points K) (points_injective K) D b a hit13 hD hb hL (line13 K)
    f hf (fun i ↦ m (row i)) hm
  rw [Finset.sum_mul]
  simp_rw [Nat.mul_right_comm _ _ k]
  exact row_bound row b (fun i ↦ m (row i)) (fun t ↦ q t * k) m hq (fun _ ↦ le_rfl) h

end Grid
end Erdos699.JetCover
