module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# From finite jet interpolation to all integral dilations

Write `J` for the intersection of the prescribed powers of point ideals.
A reduction modulo `J` of degree strictly below `D` implies that elements
of degree at most `D` generate `J`.  Reducing the coefficients of these
generators recursively then gives representatives modulo every power of `J`.
The Chinese remainder theorem turns this into simultaneous interpolation.
-/

@[expose] public section
namespace Erdos699.JetCover

set_option Elab.async false

variable {A ι : Type*} [CommRing A]

/-- Generation by elements of degree at most one, in induction form. -/
def GeneratedInDegreeOne (d : A → ℕ) : Prop :=
  ∀ P : A → Prop, (∀ x, d x ≤ 1 → P x) →
    (∀ x y, P x → P y → P (x + y)) →
    (∀ x y, d x ≤ 1 → P y → P (x * y)) → ∀ x, P x

/-- Reducing after multiplication by a linear element gives relations of degree
at most `D`. These relations already generate the whole ideal. -/
theorem bounded_generators (d : A → ℕ)
    (hadd : ∀ x y, d (x + y) ≤ max (d x) (d y))
    (hsub : ∀ x y, d (x - y) ≤ max (d x) (d y))
    (hmul : ∀ x y, d (x * y) ≤ d x + d y)
    (hgen : GeneratedInDegreeOne d) (J : Ideal A) (D : ℕ)
    (hbase : ∀ x : A, ∃ p, d p < D ∧ p - x ∈ J) :
    J ≤ Ideal.span {x | x ∈ J ∧ d x ≤ D} := by
  let L := Ideal.span {x | x ∈ J ∧ d x ≤ D}
  have hL : L ≤ J := Ideal.span_le.mpr fun _ h ↦ h.1
  have hD : 1 ≤ D := by
    obtain ⟨_, hp, _⟩ := hbase 0
    omega
  have short (x : A) (hx : d x ≤ D) : ∃ p, d p < D ∧ p - x ∈ L := by
    obtain ⟨p, hp, hm⟩ := hbase x
    exact ⟨p, hp, Ideal.subset_span ⟨hm, (hsub p x).trans (max_le hp.le hx)⟩⟩
  have reduce (x : A) : ∃ p, d p < D ∧ p - x ∈ L := by
    refine hgen (fun y ↦ ∃ p, d p < D ∧ p - y ∈ L) (fun y hy ↦ short y (hy.trans hD))
      ?_ ?_ x
    · rintro u v ⟨p, hp, hu⟩ ⟨q, hq, hv⟩
      refine ⟨p + q, (hadd p q).trans_lt (max_lt hp hq), ?_⟩
      rw [add_sub_add_comm]
      exact L.add_mem hu hv
    · rintro u v hu ⟨p, hp, hv⟩
      obtain ⟨q, hq, hqp⟩ := short (u * p) ((hmul u p).trans (by omega))
      refine ⟨q, hq, ?_⟩
      have hs := L.add_mem hqp (L.mul_mem_left u hv)
      rwa [mul_sub, sub_add_sub_cancel] at hs
  intro x hx
  obtain ⟨p, hp, hm⟩ := reduce x
  have hpJ : p ∈ J := by simpa using J.add_mem (hL hm) hx
  have hpL : p ∈ L := Ideal.subset_span ⟨hpJ, hp.le⟩
  change x ∈ L
  simpa using L.sub_mem hpL hm

/-- If `J` has generators of degree at most `D`, each extra layer costs
only `D`, independently of the initial degree bound `B`. -/
theorem reduce_pow (d : A → ℕ) (hzero : d 0 = 0)
    (hadd : ∀ x y, d (x + y) ≤ max (d x) (d y))
    (hmul : ∀ x y, d (x * y) ≤ d x + d y)
    (J : Ideal A) (D B : ℕ)
    (hspan : J ≤ Ideal.span {x | x ∈ J ∧ d x ≤ D})
    (hbase : ∀ x : A, ∃ p, d p < B ∧ p - x ∈ J) (k : ℕ) (x : A) :
    ∃ p, d p < k * D + B ∧ p - x ∈ J ^ (k + 1) := by
  induction k generalizing x with
  | zero => simpa using hbase x
  | succ k ih =>
    obtain ⟨p, hp, hpJ⟩ := hbase x
    have lift (r : A) (hr : r ∈ Ideal.span {z | z ∈ J ∧ d z ≤ D}) :
        ∀ a : A, ∃ q, d q < (k + 1) * D + B ∧ q - a * r ∈ J ^ (k + 1 + 1) := by
      induction hr using Submodule.span_induction with
      | mem z hz =>
        intro a
        obtain ⟨q, hq, hqJ⟩ := ih a
        refine ⟨q * z, (hmul q z).trans_lt ?_, ?_⟩
        · have hzD : d z ≤ D := hz.2
          rw [Nat.succ_mul]
          omega
        · rw [← sub_mul, pow_succ]
          exact Ideal.mul_mem_mul hqJ hz.1
      | zero =>
        intro a
        refine ⟨0, ?_, by simp⟩
        omega
      | add u v _ _ hu hv =>
        intro a
        obtain ⟨q, hq, hqu⟩ := hu a
        obtain ⟨s, hs, hsv⟩ := hv a
        refine ⟨q + s, (hadd q s).trans_lt (max_lt hq hs), ?_⟩
        rw [mul_add, add_sub_add_comm]
        exact add_mem hqu hsv
      | smul c u _ hu =>
        intro a
        rw [smul_eq_mul, ← mul_assoc]
        exact hu (a * c)
    obtain ⟨q, hq, hqJ⟩ := lift (x - p) (hspan (by simpa using J.neg_mem hpJ)) 1
    refine ⟨q + p, (hadd q p).trans_lt (max_lt hq (by omega)), ?_⟩
    rwa [one_mul, sub_sub_eq_add_sub] at hqJ

/-- Simultaneous interpolation at one scale forces comaximality, even when
some prescribed orders are zero. -/
theorem coprime_of_interpolation (I : ι → Ideal A)
    (h : ∀ f : ι → A, ∃ p, ∀ i, p - f i ∈ I i) :
    Pairwise (Function.onFun IsCoprime I) := by
  classical
  intro i j hij
  obtain ⟨p, hp⟩ := h (fun t ↦ if t = j then 1 else 0)
  have hi : p ∈ I i := by simpa [hij] using hp i
  have hj : 1 - p ∈ I j := by simpa using (I j).neg_mem (hp j)
  exact Ideal.isCoprime_iff_exists.mpr ⟨p, hi, 1 - p, hj, add_sub_cancel _ _⟩

variable [Finite ι]

/-- A fixed initial excess `c` is paid once. Each additional copy of the
multiplicity vector costs at most the generator bound `D`. -/
theorem amplify_with_defect (d : A → ℕ) (hzero : d 0 = 0)
    (hadd : ∀ x y, d (x + y) ≤ max (d x) (d y))
    (hmul : ∀ x y, d (x * y) ≤ d x + d y)
    (I : ι → Ideal A) (b : ι → ℕ) (D c : ℕ)
    (hspan : (⨅ i, I i ^ b i) ≤ Ideal.span {x | x ∈ (⨅ i, I i ^ b i) ∧ d x ≤ D})
    (hbase : ∀ f : ι → A, ∃ p, d p < D + c ∧ ∀ i, p - f i ∈ I i ^ b i)
    (k : ℕ) (hk : 0 < k) (f : ι → A) :
    ∃ p, d p < k * D + c ∧ ∀ i, p - f i ∈ I i ^ (k * b i) := by
  let J := fun i ↦ I i ^ b i
  have hcop : Pairwise (Function.onFun IsCoprime J) := by
    apply coprime_of_interpolation
    intro g
    obtain ⟨p, _, hp⟩ := hbase g
    exact ⟨p, hp⟩
  have hpow : Pairwise (Function.onFun IsCoprime (fun i ↦ J i ^ k)) :=
    fun _ _ hij ↦ (hcop hij).pow
  obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal hpow f
  have red (y : A) : ∃ p, d p < D + c ∧ p - y ∈ ⨅ i, J i := by
    obtain ⟨p, hp, hpy⟩ := hbase (fun _ ↦ y)
    exact ⟨p, hp, Ideal.mem_iInf.mpr hpy⟩
  obtain _ | k := k
  · exact False.elim (Nat.not_lt_zero _ hk)
  obtain ⟨p, hp, hpx⟩ := reduce_pow d hzero hadd hmul (⨅ i, J i) D (D + c) hspan red k x
  refine ⟨p, by rwa [Nat.succ_mul, add_assoc], fun i ↦ ?_⟩
  have hpJ : p - x ∈ J i ^ (k + 1) :=
    Ideal.pow_right_mono (iInf_le J i) (k + 1) hpx
  have hm := add_mem hpJ (hx i)
  rw [sub_add_sub_cancel] at hm
  rw [Nat.mul_comm, pow_mul]
  exact hm

/-- A finite interpolation certificate propagates with the same slope at
every positive integral dilation. No comaximality hypothesis is needed. -/
theorem amplify (d : A → ℕ) (hzero : d 0 = 0)
    (hadd : ∀ x y, d (x + y) ≤ max (d x) (d y))
    (hsub : ∀ x y, d (x - y) ≤ max (d x) (d y))
    (hmul : ∀ x y, d (x * y) ≤ d x + d y)
    (hgen : GeneratedInDegreeOne d) (I : ι → Ideal A) (b : ι → ℕ) (D : ℕ)
    (hbase : ∀ f : ι → A, ∃ p, d p < D ∧ ∀ i, p - f i ∈ I i ^ b i)
    (k : ℕ) (hk : 0 < k) (f : ι → A) :
    ∃ p, d p < k * D ∧ ∀ i, p - f i ∈ I i ^ (k * b i) := by
  refine amplify_with_defect d hzero hadd hmul I b D 0 ?_ hbase k hk f
  apply bounded_generators d hadd hsub hmul hgen
  intro x
  obtain ⟨p, hp, hm⟩ := hbase (fun _ ↦ x)
  exact ⟨p, hp, Ideal.mem_iInf.mpr hm⟩

open MvPolynomial

variable {σ R : Type*} [CommRing R]

/-- For multivariate polynomials it suffices to check the base interpolation
and a generator bound for the common ideal of the given fat points. -/
theorem amplify_mvPolynomial_with_defect (I : ι → Ideal (MvPolynomial σ R))
    (b : ι → ℕ) (D c : ℕ)
    (hspan : (⨅ i, I i ^ b i) ≤ Ideal.span
      {x | x ∈ (⨅ i, I i ^ b i) ∧ x.totalDegree ≤ D})
    (hbase : ∀ f : ι → MvPolynomial σ R, ∃ p : MvPolynomial σ R,
      p.totalDegree < D + c ∧ ∀ i, p - f i ∈ I i ^ b i)
    (k : ℕ) (hk : 0 < k) (f : ι → MvPolynomial σ R) :
    ∃ p : MvPolynomial σ R, p.totalDegree < k * D + c ∧
      ∀ i, p - f i ∈ I i ^ (k * b i) :=
  amplify_with_defect (A := MvPolynomial σ R) totalDegree
    (totalDegree_zero (σ := σ) (R := R)) totalDegree_add totalDegree_mul
    I b D c hspan hbase k hk f

/-- In the zero-defect case the finite interpolation statement is the only
input needed for the multivariate polynomial result. -/
theorem amplify_mvPolynomial [Nontrivial R] (I : ι → Ideal (MvPolynomial σ R))
    (b : ι → ℕ) (D : ℕ)
    (hbase : ∀ f : ι → MvPolynomial σ R, ∃ p : MvPolynomial σ R,
      p.totalDegree < D ∧ ∀ i, p - f i ∈ I i ^ b i)
    (k : ℕ) (hk : 0 < k) (f : ι → MvPolynomial σ R) :
    ∃ p : MvPolynomial σ R, p.totalDegree < k * D ∧
      ∀ i, p - f i ∈ I i ^ (k * b i) := by
  refine amplify (A := MvPolynomial σ R) totalDegree
    (totalDegree_zero (σ := σ) (R := R)) totalDegree_add totalDegree_sub totalDegree_mul
    ?_ I b D hbase k hk f
  intro P lin add mul p
  refine MvPolynomial.induction_on p (fun a ↦ lin _ (by simp)) add ?_
  intro q i hq
  rw [mul_comm]
  exact mul _ _ (by simp) hq

end Erdos699.JetCover
