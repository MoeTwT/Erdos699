module

public import Erdos699.EightGenusInterpolate
public import Erdos699.EightGenusNumbers
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.ClearExcept

/-! # A genus bound with one additional rational point

A prime equation over the ground field suffices. The extra rational
point can be singular. It is reserved for completing the interpolation
at the marked points, and does not enter the sum in the conclusion.
-/

@[expose] public section
noncomputable section
namespace Erdos699.JetCover.Intersection
open MvPolynomial Finset
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {K ι : Type} [Field K] [Fintype ι]

private def adjoin {α : Type} (x : α) (v : ι → α) : Option ι → α
  | none => x
  | some i => v i

omit [Field K] [Fintype ι] in
private theorem extend_injective {p : ι → Fin 2 → K} (hp : Function.Injective p)
    {q : Fin 2 → K} (hq : ∀ i, q ≠ p i) : Function.Injective (adjoin q p) := by
  rintro (_|i) (_|j) h
  · rfl
  · exact (hq j h).elim
  · exact (hq i h.symm).elim
  · exact congrArg some (hp h)

private theorem single_bound (p : ι → Fin 2 → K) (hp : Function.Injective p)
    (m : ι → ℕ) {f : Plane K} (hf : Prime f) (hd : 2 ≤ f.totalDegree)
    (hm : ∀ i, f ∈ pointIdeal (p i) ^ m i) (i : ι) : m i ≤ f.totalDegree := by
  classical
  have ha := auxiliary p hp m (fun j => if j = i then 1 else 0) hf hm
    (e:=1) (by omega) (by
      simp only [apply_ite tri,show tri 0 = 0 by rfl,sum_ite_eq',mem_univ,↓reduceIte]
      decide)
  simpa only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte] using ha

theorem genus (p : ι → Fin 2 → K) (hp : Function.Injective p) (m : ι → ℕ)
    {f : Plane K} (hf : Prime f) (hd : 2 ≤ f.totalDegree)
    (hm : ∀ i, f ∈ pointIdeal (p i) ^ m i)
    {q : Fin 2 → K} (hq : ∀ i, q ≠ p i) (hz : f ∈ pointIdeal q) :
    (∑ i, tri (m i-1)) ≤ tri (f.totalDegree-2) := by
  by_contra! h
  have hw (i) : m i - 1 < f.totalDegree := by
    have := single_bound p hp m hf hd hm i
    omega
  obtain ⟨v,hv,hg,hb⟩ := trim_budget _ hw h
  obtain ⟨k,hk,horder,hterm⟩ := exact_order hf.ne_zero hz
  let z := tri f.totalDegree - 1 - ∑ i, tri (v i)
  obtain ⟨r,hr,hr'⟩ := fill_budget z k hk
  obtain ⟨h₁,h₂⟩ := genus_budget _ hd
  have hm' (a) : f ∈ pointIdeal (adjoin q p a) ^ adjoin k m a := by
    cases a with
    | none => exact horder
    | some i => exact hm i
  have ht (a) : adjoin k m a < adjoin r v a → HasTerm (adjoin q p a) f (adjoin k m a) := by
    cases a with
    | none => exact fun _ => hterm
    | some i => exact fun h => (not_lt.mpr ((hv i).trans (Nat.sub_le _ _)) h).elim
  have hc : (∑ i, tri (adjoin r v i)) <
      tri f.totalDegree + ∑ i, tri (adjoin r v i - adjoin k m i) := by
    rw [Fintype.sum_option,Fintype.sum_option]
    change tri r + (∑ i, tri (v i)) < tri f.totalDegree +
      (tri (r-k) + ∑ i, tri (v i-m i))
    unfold z at hr'
    clear * - hd h₁ hb hr'
    omega
  have hx := local_auxiliary (adjoin q p) (extend_injective hp hq) (adjoin k m)
    (adjoin r v) hf hm' ht hc
  rw [Fintype.sum_option] at hx
  change k * r + (∑ i, m i * v i) ≤ f.totalDegree * (f.totalDegree-1) at hx
  have hy : 2 * (∑ i, tri (v i)) ≤ ∑ i, m i * v i := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [two_mul_tri,Nat.mul_comm (m i)]
    by_cases hi : v i = 0
    · simp [hi]
    exact Nat.mul_le_mul_left _ (by have := hv i;omega)
  unfold z at hr
  clear * - hr h₂ hg hy hx
  omega

end Erdos699.JetCover.Intersection
