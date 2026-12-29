module

public import Erdos699.EightGeoBezout
import all Erdos699.EightGeoBezout

/-! # Intersection with a different representative at each marked point

Subtracting a local multiple of the first equation preserves the local
intersection. In the quotient dimension argument this is the change of
coordinates (u,v) ↦ (u+h v,v) on pairs of multipliers.
-/

@[expose] public section
noncomputable section
namespace Erdos699.JetCover.Intersection
open MvPolynomial Module Finset
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {K ι : Type} [Field K] [Fintype ι]

private def adjusted (p : ι → Fin 2 → K) (k : ι → ℕ) (h : ι → Plane K) (A B : ℕ) :
    (space K A × space K B) →ₗ[K] ((i : ι) → Plane K ⧸ pointIdeal (p i) ^ k i) :=
  LinearMap.pi fun i => (Ideal.Quotient.mkₐ K (pointIdeal (p i) ^ k i)).toLinearMap.comp
    ((space K A).subtype.coprod ((LinearMap.mulLeft K (h i)).domRestrict (space K B)))

theorem local_bound (p : ι → Fin 2 → K) (hp : Function.Injective p)
    (m k : ι → ℕ) (h : ι → Plane K) {f g : Plane K} (hf : Prime f) (hg : ¬ f ∣ g)
    (hm : ∀ i, f ∈ pointIdeal (p i) ^ m i)
    (hk : ∀ i, g - f * h i ∈ pointIdeal (p i) ^ k i) :
    (∑ i, m i * k i) ≤ f.totalDegree * g.totalDegree := by
  let b (i : ι) := m i + k i
  obtain ⟨N,hN,hj⟩ := eventual p hp b (f.totalDegree + g.totalDegree)
  let a := (adjusted p k h (N-f.totalDegree) (N-g.totalDegree)).prod
    ((jets p m (N-g.totalDegree)).comp (LinearMap.snd K _ _))
  have he (x) (hx : a x = 0) : jets p b N (pairMap f g N x) = 0 := by
    funext i
    have hu : (x.1 : Plane K) + h i * (x.2 : Plane K) ∈ pointIdeal (p i) ^ k i :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (congrArg Prod.fst hx) i)
    have hv : (x.2 : Plane K) ∈ pointIdeal (p i) ^ m i :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (congrArg Prod.snd hx) i)
    change Ideal.Quotient.mk (pointIdeal (p i) ^ b i)
      (f * (x.1 : Plane K) + g * (x.2 : Plane K)) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have h₁ := Ideal.mul_mem_mul (hm i) hu
    have h₂ := Ideal.mul_mem_mul (hk i) hv
    rw [← pow_add] at h₁ h₂
    rw [Nat.add_comm] at h₂
    rw [show f * (x.1 : Plane K) + g * (x.2 : Plane K) =
      f * ((x.1 : Plane K) + h i * (x.2 : Plane K)) +
      (g - f * h i) * (x.2 : Plane K) by ring]
    exact add_mem h₁ h₂
  have hc := cost _ _ _ hj he
  rw [finrank_prod,finrank_prod,jets_dim,jets_dim,jets_dim,space_dim,space_dim,space_dim] at hc
  have hdim := global_dim N f.totalDegree g.totalDegree hN
  have hsy := syzygies hf hg N
  have total : (∑ i, tri (b i)) = (∑ i, tri (m i)) + (∑ i, tri (k i)) + ∑ i, m i*k i := by
    simp only [b,tri_add,sum_add_distrib]
  rw [total] at hc
  unfold tri at *
  omega

end Erdos699.JetCover.Intersection
