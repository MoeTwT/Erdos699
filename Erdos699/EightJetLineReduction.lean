module

public import Erdos699.JetDegree
public import Erdos699.JetLine
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Reducing interpolation to exceptional powers along successive lines

At each step remove a line L and lower every remaining order on L by one.
Write T for the product of the preceding line equations. If r is the sum
of the remaining orders on L, it suffices to represent T times each of
the first r powers of the coordinate along L. Most of these polynomials
already lie within the degree bound. Only the other powers need witnesses.
-/

@[expose] public section
noncomputable section
namespace Erdos699.JetCover.LineReduction
open MvPolynomial Finset
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {K ι : Type} [Field K]

/-- The graph X j = a * X k + b, with X k as the parameter. -/
structure Line (K : Type) [Field K] where
  j : Fin 2
  k : Fin 2
  ne : j ≠ k
  a : K
  b : K

namespace Line

def eqn (l : Line K) : Plane K := graphLine l.j l.k l.a l.b

def restrict (l : Line K) := graphRestrict l.j l.a l.b

theorem section_eq (l : Line K) (Q : Polynomial K) :
    l.restrict (graphLift l.k Q) = Q := by
  have h : l.restrict.comp (graphLift l.k) = RingHom.id (Polynomial K) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [restrict, graphLift, graphRestrict]
    · simp [restrict, graphLift, graphRestrict, l.ne.symm]
  exact DFunLike.congr_fun h Q

theorem restrict_eqn (l : Line K) : l.restrict l.eqn = 0 := by
  simp [eqn, restrict, graphLine, graphRestrict, l.ne.symm]

def hit (l : Line K) (v : Fin 2 → K) : Prop := v l.j = l.a * v l.k + l.b

variable [DecidableEq K]

instance (l : Line K) (v : Fin 2 → K) : Decidable (l.hit v) := by
  unfold hit
  infer_instance

private def factorAt (l : Line K) (v : Fin 2 → K) : Plane K :=
  if l.hit v then X l.k - C (v l.k) else 1 - C (eval v l.eqn)⁻¹ * l.eqn

private theorem factor_zero (l : Line K) (v : Fin 2 → K) :
    l.factorAt v ∈ pointIdeal v := by
  apply RingHom.mem_ker.mpr
  by_cases h : l.hit v
  · simp [factorAt, h]
  have he : eval v l.eqn ≠ 0 := by
    simpa [eqn, graphLine, sub_eq_zero, hit] using h
  simp [factorAt, h, inv_mul_cancel₀ he]

private theorem factor_restrict (l : Line K) (v : Fin 2 → K) :
    l.restrict (l.factorAt v) =
      if l.hit v then Polynomial.X - Polynomial.C (v l.k) else 1 := by
  by_cases h : l.hit v
  · simp [factorAt, restrict, graphRestrict, l.ne.symm, h]
  · simp [factorAt, h, l.restrict_eqn]

def rest (l : Line K) (p : ι → Fin 2 → K) (m : ι → ℕ) (i : ι) : ℕ :=
  if l.hit (p i) then m i - 1 else m i

variable [Fintype ι]

def mass (l : Line K) (p : ι → Fin 2 → K) (m : ι → ℕ) : ℕ :=
  ∑ i, if l.hit (p i) then m i else 0

private theorem divisor (l : Line K) (p : ι → Fin 2 → K) (m : ι → ℕ) :
    ∃ H : Plane K, (∀ i, H ∈ pointIdeal (p i) ^ m i) ∧
      (l.restrict H).Monic ∧ (l.restrict H).natDegree = l.mass p m := by
  let f := fun i => l.factorAt (p i) ^ m i
  refine ⟨∏ i, f i, fun i => ?_, ?_⟩
  · exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem f (mem_univ i))
      (Ideal.pow_mem_pow (l.factor_zero _) _)
  rw [map_prod]
  have h (i : ι) (_ : i ∈ univ) : (l.restrict (f i)).Monic := by
    dsimp only [f]
    rw [map_pow, factor_restrict]
    split
    · exact (Polynomial.monic_X_sub_C _).pow _
    · simp
  refine ⟨Polynomial.monic_prod_of_monic _ _ h, ?_⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ h]
  refine sum_congr rfl fun i _ => ?_
  by_cases hc : l.hit (p i) <;> simp [f, factor_restrict, hc, Polynomial.natDegree_pow]

/-- Split one polynomial modulo the requested local ideals. -/
theorem divide (l : Line K) (p : ι → Fin 2 → K) (m : ι → ℕ) (F : Plane K) :
    ∃ Q : Polynomial K, (Q = 0 ∨ Q.natDegree < l.mass p m) ∧
      ∃ G E : Plane K, (∀ i, E ∈ pointIdeal (p i) ^ m i) ∧
        F = graphLift l.k Q + l.eqn * G + E := by
  obtain ⟨H,hvan,hmo,hdeg⟩ := l.divisor p m
  let Q := l.restrict F %ₘ l.restrict H
  let E := H * graphLift l.k (l.restrict F /ₘ l.restrict H)
  have hq : Q = 0 ∨ Q.natDegree < l.mass p m := by
    by_cases hb : l.restrict H = 1
    · left
      simp [Q, hb]
    · exact Or.inr ((Polynomial.natDegree_modByMonic_lt _ hmo hb).trans_eq hdeg)
  have hres : l.restrict (F - E) = Q := by
    dsimp only [E]
    rw [map_sub, map_mul, section_eq]
    simp only [Q, Polynomial.modByMonic_eq_sub_mul_div]
  have hd : l.eqn ∣ F - E - graphLift l.k Q := by
    rw [← hres]
    exact graphLine_dvd_sub _ _ l.ne _ _ _
  obtain ⟨G,hg⟩ := hd
  refine ⟨Q, hq, G, E, fun i => Ideal.mul_mem_right _ _ (hvan i), ?_⟩
  rw [← hg]
  ring

end Line
end Erdos699.JetCover.LineReduction
