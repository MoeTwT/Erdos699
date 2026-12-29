module

public import Erdos699.EightGenusOrder
import all Erdos699.EightGeoBezout

/-! # Interpolation with local multiples of the equation

To impose contact r at a point where f has order k, one can introduce a
local multiplier of degree strictly below r−k in centred coordinates.
The exact order of f ensures that these extra unknowns do not by
themselves give a nonzero solution.
-/

@[expose] public section
noncomputable section
namespace Erdos699.JetCover.Intersection
open MvPolynomial Module Finset
set_option Elab.async false
set_option maxHeartbeats 2300000

variable {K ι : Type} [Field K] [Fintype ι]

private def conditions (p : ι → Fin 2 → K) (m r : ι → ℕ) (f : Plane K) (N : ℕ) :
    (space K N × ((i : ι) → space K (r i - m i))) →ₗ[K]
    ((i : ι) → Plane K ⧸ pointIdeal (p i) ^ r i) :=
  LinearMap.pi fun i => (Ideal.Quotient.mkₐ K (pointIdeal (p i) ^ r i)).toLinearMap.comp
    (((space K N).subtype.comp (LinearMap.fst K _ _)) -
      (LinearMap.mulLeft K f).comp ((translate (p i)).symm.toLinearMap.comp
        ((space K (r i - m i)).subtype.comp ((LinearMap.proj i).comp
          (LinearMap.snd K _ _)))))

theorem local_auxiliary (p : ι → Fin 2 → K) (hp : Function.Injective p) (m r : ι → ℕ)
    {f : Plane K} (hf : Prime f) (hm : ∀ i, f ∈ pointIdeal (p i) ^ m i)
    (ht : ∀ i, m i < r i → HasTerm (p i) f (m i))
    (hc : (∑ i, tri (r i)) < tri f.totalDegree + ∑ i, tri (r i - m i)) :
    (∑ i, m i * r i) ≤ f.totalDegree * (f.totalDegree-1) := by
  let j := conditions p m r f f.totalDegree
  have hdim : finrank K ((i : ι) → Plane K ⧸ pointIdeal (p i) ^ r i) <
      finrank K (space K f.totalDegree × ((i : ι) → space K (r i - m i))) := by
    rw [jets_dim,finrank_prod,space_dim,Module.finrank_pi_fintype]
    simp only [space_dim]
    exact hc
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=j) hdim)
  let g := (x.1 : Plane K)
  let h (i : ι) := (translate (p i)).symm (x.2 i : Plane K)
  have hv (i) : g - f * h i ∈ pointIdeal (p i) ^ r i :=
    Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (LinearMap.mem_ker.mp hx) i)
  have hn : g ≠ 0 := by
    intro hg
    refine hne (Prod.ext (Subtype.ext hg) (funext fun i => ?_))
    change x.2 i = 0
    by_cases hi : m i < r i
    · have ha := hv i
      rw [hg,zero_sub,neg_mem_iff] at ha
      exact local_zero (ht i hi) _ ha
    have hu := mem_space.mp (x.2 i).property
    exact Subtype.ext (hu.resolve_right (by omega))
  have hd : g.totalDegree < f.totalDegree := (mem_space.mp x.1.property).resolve_left hn
  have hoff : ¬ f ∣ g := fun h => hd.not_ge (totalDegree_le_of_dvd_of_isDomain h hn)
  exact (local_bound p hp m r h hf hoff hm hv).trans (Nat.mul_le_mul_left _ (by omega))

end Erdos699.JetCover.Intersection
