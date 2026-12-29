module

public import Erdos699.EightJetLift
public import Erdos699.JetPlane

/-!
# Transferring a jet obstruction to characteristic zero

Translate each monomial by the integer coordinates of the prescribed
points. Its coefficients form a single integer matrix in every
characteristic. Thus a trivial kernel in one field, at a given degree,
rules out a nonzero curve over every field of characteristic zero.
-/

@[expose] public section
noncomputable section
namespace Erdos699.JetCover.Forced
open MvPolynomial

set_option Elab.async false
set_option maxHeartbeats 1600000

variable {ι K L : Type} [Field K] [Field L]

private abbrev Exp := Fin 2 →₀ ℕ

private def entry (q : Fin 2 → ℕ) (j e : Exp) : ℤ :=
  (e.prod fun z k => ((X z : MvPolynomial (Fin 2) ℤ) + C (q z : ℤ)) ^ k).coeff j

private theorem entry_cast (q : Fin 2 → ℕ) (j e : Exp) (c : K) :
    (translate (fun z => (q z : K)) (monomial e c)).coeff j = (entry q j e : K) * c := by
  change (aeval (fun z => (X z : Plane K) + C (q z : K)) (monomial e c)).coeff j = _
  rw [aeval_monomial,algebraMap_eq,coeff_C_mul,mul_comm]
  congr 1
  unfold entry
  let f := Int.castRingHom K
  change _ = f _
  rw [← coeff_map]
  simp [Finsupp.prod,f]

private theorem translate_iff (p : Fin 2 → K) (n : ℕ) (F : Plane K) :
    F ∈ pointIdeal p ^ n ↔ ∀ e : Exp, e.degree < n → (translate p F).coeff e = 0 := by
  rw [← mem_pow_idealOfVars_iff',← map_pointIdeal,← Ideal.map_pow]
  constructor
  · exact Ideal.mem_map_of_mem (translate p : Plane K →+* Plane K)
  · intro h
    obtain ⟨G,hG,he⟩ := (Ideal.mem_map_iff_of_surjective
      (translate p : Plane K →+* Plane K) (translate p).surjective).mp h
    exact (translate p).injective (show translate p G = translate p F from he) ▸ hG

private def mat (p : ι → Fin 2 → ℕ) (m : ι → ℕ)
    (r : Σ i, {e : Exp // e.degree < m i}) (e : Exp) : ℤ :=
  entry (p r.1) r.2.val e

private theorem conditions (p : ι → Fin 2 → ℕ) (m : ι → ℕ) (s : Finset Exp) (f : Exp → K) :
    (∀ i, (∑ e ∈ s, monomial e (f e)) ∈ pointIdeal (fun z => (p i z : K)) ^ m i) ↔
      ∀ r, (∑ e ∈ s, (mat p m r e : K) * f e) = 0 := by
  simp only [translate_iff,map_sum,coeff_sum,entry_cast,mat,Sigma.forall,Subtype.forall]

/-- It suffices to check the low-degree jet kernel in one auxiliary
field. The grid can contain coincident reductions. -/
theorem transfer [CharZero K] (p : ι → Fin 2 → ℕ) (m : ι → ℕ) (d : ℕ)
    (h : ∀ G : Plane L, G.totalDegree ≤ d →
      (∀ i, G ∈ pointIdeal (fun z => (p i z : L)) ^ m i) → G = 0)
    {F : Plane K} (hd : F.totalDegree ≤ d)
    (hm : ∀ i, F ∈ pointIdeal (fun z => (p i z : K)) ^ m i) : F = 0 := by
  have ht : Trivial L F.support (mat p m) := by
    intro f hf e he
    have bound : (∑ j ∈ F.support, monomial j (f j)).totalDegree ≤ d := by
      apply totalDegree_finsetSum_le
      intro j hj
      exact (totalDegree_monomial_le ..).trans ((le_totalDegree hj).trans hd)
    have hz := h _ bound ((conditions p m _ f).mpr hf)
    have heq := congrArg (fun G : Plane L => G.coeff e) hz
    simpa [coeff_sum,coeff_monomial,he] using heq
  have hz := lift_trivial (K:=K) F.support (mat p m) ht F.coeff
    ((conditions p m _ F.coeff).mp (by rw [support_sum_monomial_coeff]; exact hm))
  exact F.as_sum.trans (Finset.sum_eq_zero (fun e he => by rw [hz e he,map_zero]))

end Erdos699.JetCover.Forced
