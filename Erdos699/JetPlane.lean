module

public import Erdos699.JetCodimension

/-!
# Bivariate polynomials and jets at an arbitrary point

The monomials below the degree bound and those in the corresponding power
of the origin ideal form complementary parts of the monomial basis. Translation
identifies the quotient at any point with the quotient at the origin.
-/

@[expose] public section
noncomputable section
namespace Erdos699.JetCover

open MvPolynomial

/-- Polynomials in the two affine coordinates over `K`. -/
abbrev Plane (K : Type) [Field K] := MvPolynomial (Fin 2) K

/-- Total degree strictly less than `n`, with the zero polynomial always included. -/
def space (K : Type) [Field K] (n : ℕ) : Submodule K (Plane K) :=
  if n = 0 then ⊥ else restrictTotalDegree (Fin 2) K (n - 1)

variable {K : Type} [Field K]

theorem mem_space {n : ℕ} {f : Plane K} :
    f ∈ space K n ↔ f = 0 ∨ f.totalDegree < n := by
  cases n with
  | zero => simp [space]
  | succ n =>
    rw [space, ite_eq_right (Nat.succ_ne_zero n), Nat.succ_sub_one, mem_restrictTotalDegree,
      Nat.lt_succ_iff]
    exact ⟨Or.inr, fun h => h.elim (fun hz => by simp [hz]) id⟩

instance space_finite (K : Type) [Field K] (n : ℕ) : FiniteDimensional K (space K n) := by
  cases n with
  | zero => exact inferInstanceAs (FiniteDimensional K (⊥ : Submodule K (Plane K)))
  | succ n => exact inferInstanceAs (FiniteDimensional K (restrictTotalDegree (Fin 2) K n))

theorem space_eq_restrictSupport (K : Type) [Field K] (n : ℕ) :
    space K n = restrictSupport K {d : Fin 2 →₀ ℕ | d.degree < n} := by
  cases n with
  | zero => simp [space, restrictSupport_eq_span]
  | succ n =>
    simp only [space, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Nat.lt_succ_iff]
    rfl

theorem degree_two (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

/-- Coordinate identification between the triangular index set and the
allowed exponent vectors. -/
def cellsEquiv (n : ℕ) : Cells n ≃ {d : Fin 2 →₀ ℕ | d.degree < n} where
  toFun c := ⟨Finsupp.ofSupportFinite ![c.1.val, c.2.val] (Set.toFinite _), by
    rw [Set.mem_ofPred_eq, degree_two]
    change c.1.val + c.2.val < n
    omega⟩
  invFun d :=
    have h : d.val 0 + d.val 1 < n := by rw [← degree_two]; exact d.property
    ⟨⟨d.val 0, by omega⟩, ⟨d.val 1, by dsimp; omega⟩⟩
  left_inv := by rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; rfl
  right_inv d := Subtype.ext (Finsupp.ofSupportFinite_fin_two_eq d.val)

theorem space_dim (K : Type) [Field K] (n : ℕ) :
    Module.finrank K (space K n) = n * (n + 1) / 2 := by
  rw [space_eq_restrictSupport]
  exact (Module.finrank_eq_card_basis
    ((basisRestrictSupport K _).reindex (cellsEquiv n).symm)).trans (card_cells n)

/-- The ideal of polynomials vanishing at `p`. -/
def pointIdeal (p : Fin 2 → K) : Ideal (Plane K) := RingHom.ker (MvPolynomial.eval p)

theorem origin_compl (K : Type) [Field K] (n : ℕ) :
    IsCompl ((idealOfVars (Fin 2) K ^ n).restrictScalars K) (space K n) := by
  rw [pow_idealOfVars, restrictScalars_restrictSupportIdeal, space_eq_restrictSupport,
    restrictSupport_eq_span, restrictSupport_eq_span]
  have hc : IsCompl {d : Fin 2 →₀ ℕ | n ≤ d.degree} {d | d.degree < n} := by
    simpa only [Set.compl_ofPred, not_le] using
      (isCompl_compl (x := {d : Fin 2 →₀ ℕ | n ≤ d.degree}))
  let b := basisMonomials (Fin 2) K
  exact b.linearIndependent.isCompl_span_image b.span_eq hc

/-- Substitution `X i ↦ X i + p i` carries the point `p` to the origin. -/
def translate (p : Fin 2 → K) : Plane K ≃ₐ[K] Plane K :=
  AlgEquiv.ofAlgHom (aeval fun i => X i + C (p i)) (aeval fun i => X i - C (p i))
    (by ext i; simp [algebraMap_eq]) (by ext i; simp [algebraMap_eq])

private theorem origin_mem (f : Plane K) :
    f ∈ idealOfVars (Fin 2) K ↔ constantCoeff f = 0 := by
  simpa only [pow_one, Nat.lt_one_iff, Finsupp.degree_eq_zero_iff, forall_eq,
    constantCoeff_eq] using mem_pow_idealOfVars_iff' 1 f

theorem map_pointIdeal (p : Fin 2 → K) :
    Ideal.map (translate p : Plane K →+* Plane K) (pointIdeal p) = idealOfVars (Fin 2) K := by
  have he : constantCoeff.comp (translate p : Plane K →+* Plane K) = MvPolynomial.eval p := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change constantCoeff (aeval (fun i => X i + C (p i)) (C r)) = _
      simp [algebraMap_eq]
    · intro i
      change constantCoeff (aeval (fun i => X i + C (p i)) (X i)) = _
      simp
  have hp : pointIdeal p =
      Ideal.comap (translate p : Plane K →+* Plane K) (idealOfVars (Fin 2) K) := by
    ext f
    rw [pointIdeal, RingHom.mem_ker, Ideal.mem_comap, origin_mem, ← he, RingHom.comp_apply]
  rw [hp]
  exact Ideal.map_comap_of_surjective (translate p : Plane K →+* Plane K)
    (translate p).surjective _

/-- The quotient at `p` is identified with the low-degree part in translated
coordinates, including the zero quotient when `n = 0`. -/
def pointEquiv (p : Fin 2 → K) (n : ℕ) : (Plane K ⧸ pointIdeal p ^ n) ≃ₗ[K] space K n :=
  (Ideal.quotientEquivAlg (pointIdeal p ^ n) (idealOfVars (Fin 2) K ^ n) (translate p)
    (by rw [Ideal.map_pow, map_pointIdeal])).toLinearEquiv ≪≫ₗ
  (Submodule.Quotient.restrictScalarsEquiv K (idealOfVars (Fin 2) K ^ n)).symm ≪≫ₗ
  Submodule.quotientEquivOfIsCompl _ _ (origin_compl K n)

instance point_finite (p : Fin 2 → K) (n : ℕ) :
    FiniteDimensional K (Plane K ⧸ pointIdeal p ^ n) :=
  (pointEquiv p n).symm.finiteDimensional

theorem point_dim (p : Fin 2 → K) (n : ℕ) :
    Module.finrank K (Plane K ⧸ pointIdeal p ^ n) = n * (n + 1) / 2 :=
  (pointEquiv p n).finrank_eq.trans (space_dim K n)

end Erdos699.JetCover
