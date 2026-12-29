module

public import Erdos699.EightGenusLocal
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finset.Max

/-! # Exact order at an auxiliary rational point

Degree-lexicographic order detects a nonzero low term of the product.
We use this for the local multiples of the equation in the auxiliary
interpolation space.
-/

@[expose] public section
noncomputable section
namespace Erdos699.JetCover.Intersection
open MvPolynomial Finset
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {K : Type} [Field K]

def HasTerm (p : Fin 2 → K) (f : Plane K) (k : ℕ) : Prop :=
  ∃ a ∈ (translate p f).support, a.degree ≤ k

theorem at_power {p : Fin 2 → K} {f : Plane K} {k : ℕ} :
    f ∈ pointIdeal p ^ k ↔ ∀ a ∈ (translate p f).support, k ≤ a.degree := by
  let T := translate p
  have he : f ∈ pointIdeal p ^ k ↔ T f ∈ Ideal.map (T : Plane K →+* Plane K)
      (pointIdeal p ^ k) := by
    refine ⟨fun h => Ideal.mem_map_of_mem _ h,fun h => ?_⟩
    obtain ⟨x,hx,hx'⟩ := (Ideal.mem_map_iff_of_surjective _ T.surjective).mp h
    exact (T.injective hx') ▸ hx
  rw [he,show T = translate p by rfl,Ideal.map_pow,map_pointIdeal,mem_pow_idealOfVars_iff']
  constructor
  · intro h a ha
    exact le_of_not_gt fun hl => mem_support_iff.mp ha (h a hl)
  · intro h a hl
    exact notMem_support_iff.mp fun ha => hl.not_ge (h a ha)

theorem exact_order {p : Fin 2 → K} {f : Plane K} (hf : f ≠ 0) (hz : f ∈ pointIdeal p) :
    ∃ k : ℕ, 0 < k ∧ f ∈ pointIdeal p ^ k ∧ HasTerm p f k := by
  have hne : translate p f ≠ 0 := (map_ne_zero_iff _ (translate p).injective).mpr hf
  obtain ⟨a,ha,hmin⟩ := exists_min_image (translate p f).support
    (fun a => a.degree) (support_nonempty.mpr hne)
  have h1 : f ∈ pointIdeal p ^ 1 := by rwa [pow_one]
  exact ⟨a.degree,at_power.mp h1 a ha,at_power.mpr hmin,a,ha,le_rfl⟩

private theorem first_term {f : Plane K} {k : ℕ}
    (hp : ∃ a ∈ f.support, a.degree ≤ k) :
    ∃ a ∈ f.support, a.degree ≤ k ∧ ∀ e ∈ f.support, toDegLex a ≤ toDegLex e := by
  obtain ⟨e, he, hk⟩ := hp
  obtain ⟨d, hd, hm⟩ := exists_min_image f.support toDegLex ⟨e, he⟩
  exact ⟨d,hd,(Finsupp.DegLex.monotone_degree (hm e he)).trans hk,hm⟩

private theorem low_product {f g : Plane K} {k l : ℕ}
    (hf : ∃ a ∈ f.support, a.degree ≤ k) (hg : ∃ b ∈ g.support, b.degree < l) :
    ∃ c ∈ (f*g).support, c.degree < k+l := by
  obtain ⟨e,he,hel⟩ := hg
  obtain ⟨a, ha, hk, hmin⟩ := first_term hf
  obtain ⟨b, hb, hl, hmin'⟩ := first_term (f:=g) (k:=e.degree) ⟨e,he,le_rfl⟩
  refine ⟨a+b, mem_support_iff.mpr ?_, ?_⟩
  · rw [MvPolynomial.coeff_mul, sum_eq_single_of_mem (a,b) (mem_antidiagonal.mpr rfl)]
    · exact mul_ne_zero (mem_support_iff.mp ha) (mem_support_iff.mp hb)
    rintro ⟨i,j⟩ hij hne
    change f.coeff i * g.coeff j = 0
    by_cases hi : i ∈ f.support
    · by_cases hj : j ∈ g.support
      · have he : i + j = a + b := mem_antidiagonal.mp hij
        have hia : i ≠ a := by
          rintro rfl
          exact hne (Prod.ext rfl (add_left_cancel he))
        have hlt := add_lt_add_of_lt_of_le
          (lt_of_le_of_ne (hmin i hi) (fun h => hia (toDegLex_injective h.symm))) (hmin' j hj)
        rw [← toDegLex_add, ← toDegLex_add, he] at hlt
        exact (lt_irrefl _ hlt).elim
      · rw [notMem_support_iff.mp hj, mul_zero]
    · rw [notMem_support_iff.mp hi, zero_mul]
  · simp only [degree_two,add_apply] at hk hl hel ⊢
    omega

theorem local_zero {p : Fin 2 → K} {f : Plane K} {k r : ℕ}
    (ht : HasTerm p f k) (h : space K (r-k))
    (hz : f * (translate p).symm (h : Plane K) ∈ pointIdeal p ^ r) : h = 0 := by
  by_contra hn
  have hne : (h : Plane K) ≠ 0 := fun he => hn (Subtype.ext he)
  have hd := (mem_space.mp h.property).resolve_left hne
  obtain ⟨b,hb⟩ := support_nonempty.mpr hne
  have hl : b.degree < r-k := (le_totalDegree hb).trans_lt hd
  obtain ⟨a,ha,hk⟩ := low_product ht (g:=(h : Plane K)) ⟨b,hb,hl⟩
  have hi := at_power.mp hz
  rw [map_mul,AlgEquiv.apply_symm_apply] at hi
  have := hi a ha
  omega

end Erdos699.JetCover.Intersection
