module

public import Erdos699.EightJetIntegralMatrix
public import Erdos699.EightMultiSize
public import Erdos699.EightContactLinear
public import Erdos699.JetDegree

/-!
# From interpolation over a prime field to an integral auxiliary curve

The matrix of the translated monomials represents the same jet map in
every characteristic. Surjectivity modulo the prime gives a lift of each
individual modular solution, preserving every coefficient modulo the prime.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.JetLift
open Matrix Finset JetCover MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2000000000

variable {ι K : Type} [Field K]
private abbrev Slot (m : ι → ℕ) := Σ i, Cells (m i)

private def cell {b : ℕ} (i : Cells b) : Exp2 := (cellsEquiv b i).val

private theorem cell_injective (b : ℕ) : Function.Injective (cell (b:=b)) := by
  intro i j h
  exact (cellsEquiv b).injective (Subtype.ext h)

private def poly {R : Type} [CommSemiring R] {d : ℕ} (v : ↥(indices d) → R) :
    MvPolynomial (Fin 2) R := ∑ j, monomial j.val (v j)

private theorem coeff_poly {R : Type} [CommSemiring R] {d : ℕ} (v : ↥(indices d) → R)
    (e : ↥(indices d)) : (poly v).coeff e.val = v e := by
  rw [poly,MvPolynomial.coeff_sum,sum_eq_single e]
  · simp
  · intro j _ h
    rw [coeff_monomial]
    split
    · next he => exact (h (Subtype.ext he.symm)).elim
    rfl
  simp

private theorem degree_poly {R : Type} [CommSemiring R] {d : ℕ} (v : ↥(indices d) → R) :
    (poly v).totalDegree ≤ d := by
  unfold poly
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_monomial_le ..).trans ?_
  exact (exp_sum j.val).le.trans (mem_indices.mp j.property)

private theorem capture {R : Type} [CommSemiring R] {d : ℕ} (F : MvPolynomial (Fin 2) R)
    (e : Exp2) (hn : e ∉ indices d) (hf : F.totalDegree ≤ d) : F.coeff e = 0 := by
  by_contra hne
  apply hn
  rw [mem_indices,← exp_sum]
  exact (le_totalDegree (mem_support_iff.mpr hne)).trans hf

private theorem rebuild {d : ℕ} (F : Plane K) (hf : F.totalDegree ≤ d) :
    poly (fun j : ↥(indices d) => F.coeff j.val) = F := by
  ext e
  by_cases he : e ∈ indices d
  · exact coeff_poly _ ⟨e,he⟩
  rw [capture _ _ he (degree_poly _),capture F e he hf]

private def jetsMatrix (a : ι → Fin 2 → ℕ) (m : ι → ℕ) (d : ℕ) :
    Matrix (Slot m) ↥(indices d) ℤ :=
  Matrix.of fun i j =>
    (shiftAt (fun z => (a i.1 z : ℤ)) (monomial j.val 1)).coeff (cell i.2)

private theorem mod_entry (a : Fin 2 → ℕ) (e j : Exp2) (v : K) :
    (translate (fun z => (a z : K)) (monomial e v)).coeff j =
      (((shiftAt (fun z => (a z : ℤ)) (monomial e 1)).coeff j : ℤ) : K) * v := by
  change (aeval (fun i => (X i : Plane K) + C (a i : K)) (monomial e v)).coeff j =
    (((aeval (fun i => (X i : Biv) + C (a i : ℤ)) (monomial e (1:ℤ))).coeff j : ℤ) : K) * v
  rw [aeval_monomial,algebraMap_eq,coeff_C_mul,mul_comm,aeval_monomial,
    algebraMap_eq,map_one,one_mul]
  congr 1
  let φ := Int.castRingHom K
  change _ = φ _
  rw [← coeff_map]
  simp [Finsupp.prod,φ]

private theorem zero_at {q : Fin 2 → K} {b : ℕ} {f : Plane K}
    (h : f ∈ pointIdeal q ^ b) (e : Exp2) (he : e.degree < b) :
    (translate q f).coeff e = 0 := by
  have hu : translate q f ∈ Ideal.map (translate q : Plane K →+* Plane K) (pointIdeal q ^ b) :=
    Ideal.mem_map_of_mem _ h
  rw [Ideal.map_pow,map_pointIdeal,mem_pow_idealOfVars_iff'] at hu
  exact hu e he

private theorem mod_eval (a : ι → Fin 2 → ℕ) (m : ι → ℕ) (d : ℕ) (F : Plane K)
    (hf : F.totalDegree ≤ d) (r : Slot m) :
    ((jetsMatrix a m d).map (Int.castRingHom K) *ᵥ
      (fun j => F.coeff j.val)) r =
      (translate (fun z => (a r.1 z : K)) F).coeff (cell r.2) := by
  conv_rhs => rw [← rebuild F hf,poly,map_sum,MvPolynomial.coeff_sum]
  simp only [Matrix.mulVec,dotProduct,jetsMatrix,Matrix.map_apply,Matrix.of_apply,
    Int.coe_castRingHom,mod_entry]

private theorem mod_zero (a : ι → Fin 2 → ℕ) (m : ι → ℕ) (d : ℕ) (F : Plane K)
    (hf : F.totalDegree ≤ d)
    (hz : ∀ i, F ∈ pointIdeal (fun z => (a i z : K)) ^ m i) :
    (jetsMatrix a m d).map (Int.castRingHom K) *ᵥ
      (fun j => F.coeff j.val) = 0 := by
  funext r
  rw [mod_eval _ _ _ _ hf]
  exact zero_at (hz r.1) _
    (cellsEquiv _ r.2).property

private theorem onto (a : ι → Fin 2 → ℕ) (m : ι → ℕ) (d : ℕ)
    (hs : Interpolates (fun i z => (a i z : K)) m (d+1)) :
    Function.Surjective ((jetsMatrix a m d).map (Int.castRingHom K)).mulVec := by
  classical
  intro y
  let q := fun i z => (a i z : K)
  let t : ι → Plane K := fun i =>
    (JetCover.translate (q i)).symm (∑ j : Cells (m i), monomial (cell j) (y ⟨i,j⟩))
  obtain ⟨F,hf,h⟩ := hs t
  refine ⟨fun j => F.coeff j.val,?_⟩
  funext r
  rw [mod_eval _ _ _ _ (Nat.le_of_lt_succ hf)]
  have hv := zero_at (h r.1) (cell r.2)
    (cellsEquiv _ r.2).property
  rw [map_sub,AddMonoidAlgebra.coeff_sub,sub_apply,sub_eq_zero] at hv
  rw [hv]
  change (JetCover.translate (q r.1) (t r.1)).coeff (cell r.2) = _
  dsimp only [t]
  rw [AlgEquiv.apply_symm_apply,MvPolynomial.coeff_sum,sum_eq_single r.2]
  · simp
  · intro k _ hk
    rw [coeff_monomial]
    split
    · next he => exact (hk (cell_injective _ he.symm)).elim
    rfl
  simp

private theorem int_zero (a : ι → Fin 2 → ℕ) (m : ι → ℕ) (d : ℕ)
    (v : ↥(indices d) → ℤ) (hv : jetsMatrix a m d *ᵥ v = 0)
    (i : ι) (e : Exp2) (he : e 0 + e 1 < m i) :
    (shiftAt (fun z => (a i z : ℤ)) (poly v)).coeff e = 0 := by
  let j := (cellsEquiv (m i)).symm ⟨e,by change e.degree < m i; rwa [degree_two]⟩
  have hje : cell j = e := congrArg Subtype.val ((cellsEquiv (m i)).apply_symm_apply _)
  have hu := congrFun hv ⟨i,j⟩
  simp only [Matrix.mulVec,dotProduct,jetsMatrix,Matrix.of_apply,hje,Pi.zero_apply] at hu
  rw [poly,map_sum,MvPolynomial.coeff_sum,← hu]
  apply sum_congr rfl
  intro r _
  have hc (x : ℤ) : shiftAt (fun z => (a i z : ℤ)) (C x) = C x := aeval_C _ _
  rw [show (monomial r.val (v r) : Biv) = C (v r) * monomial r.val 1 by
    rw [C_mul_monomial,mul_one],map_mul,hc,coeff_C_mul,mul_comm]

theorem lift [Fintype ι] {p d : ℕ} [Fact p.Prime] (hp : p ≤ 2^20) (hd : d ≤ 100)
    (a : ι → Fin 2 → ℕ) (m : ι → ℕ) (ha : ∀ i j, a i j ≤ 7)
    (hs : Interpolates (fun i z => (a i z : ZMod p)) m (d+1))
    {h : Plane (ZMod p)} (hh : h ∈ space (ZMod p) (d+1))
    (hm : ∀ i, h ∈ pointIdeal (fun z => (a i z : ZMod p)) ^ m i) :
    ∃ F : Biv, F.totalDegree ≤ d ∧ (∀ e, (F.coeff e).natAbs ≤ 2^2000000) ∧
      MvPolynomial.map (Int.castRingHom (ZMod p)) F = h ∧
      ∀ i, ∀ e : Exp2, e 0 + e 1 < m i →
        (shiftAt (fun z => (a i z : ℤ)) F).coeff e = 0 := by
  classical
  have hdeg : h.totalDegree ≤ d := by
    rcases mem_space.mp hh with h0|h0
    · simp [h0]
    exact Nat.le_of_lt_succ h0
  have hc : Fintype.card ↥(indices d) ≤ 5151 := by
    rw [Fintype.card_coe,Multi.size,Multi.triangle]
    exact (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hd 1)
      (Nat.add_le_add_right hd 2))).trans (by decide)
  have hb (i : Slot m) (j : ↥(indices d)) : ((jetsMatrix a m d) i j).natAbs ≤ 2^300 := by
    have hq (z) : (a i.1 z : ℤ).natAbs ≤ 7 := by simpa using ha i.1 z
    apply (translate_monomial_le hq j.val (cell i.2)).trans
    exact (Nat.pow_le_pow_right (by decide : 0 < 7+1)
      ((mem_indices.mp j.property).trans hd)).trans (by decide)
  obtain ⟨v,hv,he,ht⟩ := lift_kernel hp (jetsMatrix a m d) hc hb
    (onto a m d hs) _ (mod_zero a m d h hdeg hm)
  refine ⟨poly v,degree_poly v,?_,?_,int_zero a m d v hv⟩
  · intro e
    by_cases hx : e ∈ indices d
    · rw [coeff_poly v ⟨e,hx⟩]
      exact ht _
    rw [capture _ _ hx (degree_poly _)]
    exact Nat.zero_le _
  ext e
  rw [coeff_map]
  by_cases hx : e ∈ indices d
  · rw [coeff_poly v ⟨e,hx⟩]
    exact he _
  rw [capture _ _ hx (degree_poly _),capture h e hx hdeg,map_zero]

end Erdos699.Peaks.Eight.Quint.JetLift
