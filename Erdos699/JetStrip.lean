module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.GroupWithZero.Defs

/-!
# Transferring a weighted degree bound across line factors

The coefficients `a` distribute the budget `D - R` among selected lines.
They need not equal the numbers `e` of copies removed from a polynomial.
The former control the residual polynomial via the line estimates. Each
removed copy can then be restored at a cost of at most `D`.
-/

@[expose] public section
namespace Erdos699.JetCover

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem incidence_sum (w : κ → ℕ) (M : κ → ι → ℕ) (v : ι → ℕ) :
    (∑ i, (∑ l, w l * M l i) * v i) = ∑ l, w l * ∑ i, M l i * v i := by
  simp_rw [Finset.sum_mul, Nat.mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

/-- On a residual object satisfying the line estimates, distribute the
additional weight at each point among the lines through that point. -/
theorem strip_residual (D R : ℕ) (b r : ι → ℕ) (a : κ → ℕ) (M : κ → ι → ℕ)
    (hD : D = R + ∑ l, a l) (hb : ∀ i, b i ≤ r i + ∑ l, a l * M l i)
    (d : ℕ) (m : ι → ℕ) (hr : (∑ i, r i * m i) ≤ R * d)
    (hI : ∀ l, (∑ i, M l i * m i) ≤ d) :
    (∑ i, b i * m i) ≤ D * d := by
  calc
    _ ≤ ∑ i, (r i + ∑ l, a l * M l i) * m i :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hb i)
    _ = (∑ i, r i * m i) + ∑ l, a l * ∑ i, M l i * m i := by
      simp_rw [Nat.add_mul, Finset.sum_add_distrib, incidence_sum]
    _ ≤ R * d + ∑ l, a l * d :=
      Nat.add_le_add hr (Finset.sum_le_sum fun l _ => Nat.mul_le_mul_left _ (hI l))
    _ = D * d := by rw [hD, Nat.add_mul, Finset.sum_mul]

/-- Restore an arbitrary multiset of removed lines to the residual object. -/
theorem strip_transfer (D R : ℕ) (b r : ι → ℕ) (a : κ → ℕ) (M : κ → ι → ℕ)
    (hD : D = R + ∑ l, a l) (hb : ∀ i, b i ≤ r i + ∑ l, a l * M l i)
    (hL : ∀ l, (∑ i, b i * M l i) ≤ D)
    (d d' : ℕ) (m m' : ι → ℕ) (e : κ → ℕ)
    (hd : d = d' + ∑ l, e l) (hm : ∀ i, m i = m' i + ∑ l, e l * M l i)
    (hr : (∑ i, r i * m' i) ≤ R * d') (hI : ∀ l, (∑ i, M l i * m' i) ≤ d') :
    (∑ i, b i * m i) ≤ D * d := by
  have hrest := strip_residual D R b r a M hD hb d' m' hr hI
  simp_rw [hm, Nat.mul_add, Finset.sum_add_distrib]
  rw [hd, Nat.mul_add]
  refine Nat.add_le_add hrest ?_
  calc
    _ = ∑ i, (∑ l, e l * M l i) * b i := Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _
    _ = ∑ l, e l * ∑ i, M l i * b i := incidence_sum e M b
    _ ≤ ∑ l, e l * D := by
      refine Finset.sum_le_sum fun l _ => Nat.mul_le_mul_left _ ?_
      simpa only [Nat.mul_comm] using hL l
    _ = D * ∑ l, e l := by rw [← Finset.sum_mul, Nat.mul_comm]

/-- Induction on degree avoids a simultaneous choice of factor counts.
An object can be a nonzero polynomial, or any type with the same descent. -/
theorem strip_induction_le {A : Type*} (D R : ℕ) (b r : ι → ℕ) (a : κ → ℕ)
    (M : κ → ι → ℕ) (hD : D = R + ∑ l, a l)
    (hb : ∀ i, b i ≤ r i + ∑ l, a l * M l i) (hL : ∀ l, (∑ i, b i * M l i) ≤ D)
    (d : A → ℕ) (m : A → ι → ℕ) (hr : ∀ f, (∑ i, r i * m f i) ≤ R * d f)
    (hstep : ∀ f, (∃ g l, d f = d g + 1 ∧ ∀ i, m f i ≤ m g i + M l i) ∨
      (∀ l, (∑ i, M l i * m f i) ≤ d f)) (f : A) :
    (∑ i, b i * m f i) ≤ D * d f := by
  induction n : d f using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    subst n
    rcases hstep f with ⟨g, l, hg, hm⟩ | hI
    · have hprev := ih (d g) (by omega) g rfl
      rw [hg, Nat.mul_succ]
      calc
        _ ≤ ∑ i, b i * (m g i + M l i) :=
          Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hm i)
        _ = (∑ i, b i * m g i) + ∑ i, b i * M l i := by
          simp_rw [Nat.mul_add, Finset.sum_add_distrib]
        _ ≤ _ := Nat.add_le_add hprev (hL l)
    · exact strip_residual D R b r a M hD hb (d f) (m f) (hr f) hI

/-- Specialization to exact multiplicities. -/
theorem strip_induction {A : Type*} (D R : ℕ) (b r : ι → ℕ) (a : κ → ℕ)
    (M : κ → ι → ℕ) (hD : D = R + ∑ l, a l)
    (hb : ∀ i, b i ≤ r i + ∑ l, a l * M l i) (hL : ∀ l, (∑ i, b i * M l i) ≤ D)
    (d : A → ℕ) (m : A → ι → ℕ) (hr : ∀ f, (∑ i, r i * m f i) ≤ R * d f)
    (hstep : ∀ f, (∃ g l, d f = d g + 1 ∧ ∀ i, m f i = m g i + M l i) ∨
      (∀ l, (∑ i, M l i * m f i) ≤ d f)) (f : A) :
    (∑ i, b i * m f i) ≤ D * d f := by
  refine strip_induction_le D R b r a M hD hb hL d m hr ?_ f
  intro x
  rcases hstep x with ⟨g, l, hg, hm⟩ | hI
  · exact Or.inl ⟨g, l, hg, fun i => (hm i).le⟩
  · exact Or.inr hI

/-- Application to nonzero products. The only required restriction estimate
is for lines that do not divide the given element. -/
theorem strip_mul {A : Type*} [CommMonoidWithZero A]
    (D R : ℕ) (b r : ι → ℕ) (a : κ → ℕ) (M : κ → ι → ℕ)
    (hD : D = R + ∑ l, a l) (hb : ∀ i, b i ≤ r i + ∑ l, a l * M l i)
    (hL : ∀ l, (∑ i, b i * M l i) ≤ D)
    (d : A → ℕ) (m : A → ι → ℕ) (line : κ → A)
    (hd : ∀ f g, f ≠ 0 → g ≠ 0 → d (f * g) = d f + d g)
    (hm : ∀ f g, f ≠ 0 → g ≠ 0 → ∀ i, m (f * g) i = m f i + m g i)
    (hdl : ∀ l, d (line l) = 1) (hml : ∀ l i, m (line l) i = M l i)
    (hr : ∀ f, f ≠ 0 → (∑ i, r i * m f i) ≤ R * d f)
    (hI : ∀ f, f ≠ 0 → ∀ l, ¬line l ∣ f → (∑ i, M l i * m f i) ≤ d f)
    (f : A) (hf : f ≠ 0) : (∑ i, b i * m f i) ≤ D * d f := by
  refine strip_induction D R b r a M hD hb hL (fun x : {x : A // x ≠ 0} => d x.1)
    (fun x => m x.1) (fun x => hr x.1 x.2) ?_ ⟨f, hf⟩
  intro x
  by_cases hx : ∃ l, line l ∣ x.1
  · obtain ⟨l, g, hg⟩ := hx
    rw [mul_comm] at hg
    have hg0 : g ≠ 0 := by
      intro h
      exact x.2 (by rw [hg, h, zero_mul])
    have hl0 : line l ≠ 0 := by
      intro h
      exact x.2 (by rw [hg, h, mul_zero])
    refine Or.inl ⟨⟨g, hg0⟩, l, ?_, ?_⟩
    · change d x.1 = d g + 1
      rw [hg, hd g _ hg0 hl0, hdl]
    · intro i
      change m x.1 i = m g i + M l i
      rw [hg, hm g _ hg0 hl0, hml]
  · exact Or.inr fun l => hI x.1 x.2 l (fun h => hx ⟨l, h⟩)

end Erdos699.JetCover
