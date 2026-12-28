module

public import Erdos699.JetAmplify
public import Erdos699.JetPlane
public import Erdos699.JetGrowth

/-!
# A finite interpolation test for a bound in every degree

Interpolating jets once gives a family of surjective maps. Multiplication by
the polynomial under test embeds a smaller space into the kernel of the
large jet map whenever the smaller jets vanish. Comparing dimensions and
taking a sufficiently large integer scale gives the bound, with no
irreducibility hypothesis and over an arbitrary field.
-/

@[expose] public section
noncomputable section
namespace Erdos699.JetCover

open Module MvPolynomial
variable {K ι : Type} [Field K]

/-- Each target can be any polynomial representing the desired local jet.
The strict degree convention is important for amplification. -/
def Interpolates (p : ι → Fin 2 → K) (b : ι → ℕ) (D : ℕ) : Prop :=
  ∀ f : ι → Plane K, ∃ g : Plane K, g.totalDegree < D ∧
    ∀ i, g - f i ∈ pointIdeal (p i) ^ b i

def jets (p : ι → Fin 2 → K) (b : ι → ℕ) (N : ℕ) :
    space K N →ₗ[K] ((i : ι) → Plane K ⧸ pointIdeal (p i) ^ b i) :=
  LinearMap.pi fun i =>
    (Ideal.Quotient.mkₐ K (pointIdeal (p i) ^ b i)).toLinearMap.domRestrict _

theorem jets_onto (p : ι → Fin 2 → K) (b : ι → ℕ) (N : ℕ)
    (h : Interpolates p b N) : Function.Surjective (jets p b N) := by
  intro y
  choose f hf using fun i => Ideal.Quotient.mk_surjective (y i)
  obtain ⟨g,hg,e⟩ := h f
  refine ⟨⟨g,mem_space.mpr (Or.inr hg)⟩, ?_⟩
  funext i
  exact (Ideal.Quotient.eq.mpr (e i)).trans (hf i)

private theorem bundle_rank [Fintype ι] (p : ι → Fin 2 → K) (b : ι → ℕ) :
    finrank K ((i : ι) → Plane K ⧸ pointIdeal (p i) ^ b i) =
      ∑ i, tri (b i) := by
  exact (Module.finrank_pi_fintype K
    (M := fun i => Plane K ⧸ pointIdeal (p i) ^ b i)).trans
    (Finset.sum_congr rfl fun i _ => point_dim (p i) (b i))

theorem count_at [Fintype ι] (p : ι → Fin 2 → K) (b m : ι → ℕ) (N : ℕ)
    (f : Plane K) (hf : f ≠ 0) (hm : ∀ i, m i ≤ b i)
    (hvan : ∀ i, f ∈ pointIdeal (p i) ^ m i) (h : Interpolates p b N) :
    (∑ i, tri (b i)) + tri (N - f.totalDegree) ≤
      tri N + ∑ i, tri (b i - m i) := by
  let u : space K (N - f.totalDegree) →ₗ[K] space K N :=
    ((LinearMap.mulLeft K f).domRestrict (space K (N - f.totalDegree))).codRestrict _ (by
      intro g
      change f * (g : Plane K) ∈ space K N
      rcases mem_space.mp g.property with h0 | hg
      · exact mem_space.mpr (Or.inl (by rw [h0, mul_zero]))
      · exact mem_space.mpr (Or.inr ((totalDegree_mul _ _).trans_lt (by omega))))
  have hu : Function.Injective u := by
    intro a c hac
    exact Subtype.ext (mul_left_cancel₀ hf (congrArg Subtype.val hac))
  let a := jets p (fun i => b i - m i) (N - f.totalDegree)
  have hk (x) (hx : a x = 0) : jets p b N (u x) = 0 := by
    funext i
    have hx' : (x : Plane K) ∈ pointIdeal (p i) ^ (b i - m i) :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx i)
    change Ideal.Quotient.mk (pointIdeal (p i) ^ b i) (f * (x : Plane K)) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hm' := Ideal.mul_mem_mul (hvan i) hx'
    rw [← pow_add, Nat.add_sub_of_le (hm i)] at hm'
    exact hm'
  have hv := codim_le (jets p b N) u a (jets_onto p b N h) hu hk
  rw [bundle_rank, bundle_rank, space_dim, space_dim] at hv
  exact hv

private theorem positive_degree_bound [Fintype ι] (p : ι → Fin 2 → K)
    (b m : ι → ℕ) (D : ℕ) (hD : 0 < D) (hb : ∀ i, 0 < b i)
    (h : Interpolates p b D) (f : Plane K) (hf : f ≠ 0)
    (hvan : ∀ i, f ∈ pointIdeal (p i) ^ m i) :
    (∑ i, b i * m i) ≤ D * f.totalDegree := by
  apply weighted_bound D f.totalDegree b m hD hb
  intro k hk _ hm
  exact count_at p (fun i => k * b i) m (k * D) f hf hm hvan
    (amplify_mvPolynomial (fun i => pointIdeal (p i)) b D h k hk)

/-- One finite jet interpolation problem suffices for all degrees and all
prescribed orders of vanishing. Points of weight zero can be discarded. -/
theorem degree_bound [Fintype ι] (p : ι → Fin 2 → K) (b m : ι → ℕ)
    (D : ℕ) (hD : 0 < D) (h : Interpolates p b D)
    (f : Plane K) (hf : f ≠ 0) (hvan : ∀ i, f ∈ pointIdeal (p i) ^ m i) :
    (∑ i, b i * m i) ≤ D * f.totalDegree := by
  classical
  let S := {i : ι // 0 < b i}
  have hh : Interpolates (fun i : S => p i) (fun i : S => b i) D := by
    intro y
    obtain ⟨g,hg,he⟩ := h (fun i => if hi : 0 < b i then y ⟨i,hi⟩ else 0)
    refine ⟨g,hg,fun i => ?_⟩
    simpa only [dite_eq_left i.property] using he i.val
  have hz : ∑ i : {i : ι // ¬0 < b i}, b i * m i = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [Nat.eq_zero_of_not_pos i.property, zero_mul]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < b i) (fun i => b i * m i),
    hz, add_zero]
  exact positive_degree_bound (fun i : S => p i) (fun i => b i) (fun i => m i) D
    hD (fun i => i.property) hh f hf (fun i => hvan i)

end Erdos699.JetCover
