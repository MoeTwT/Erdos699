module

public import Erdos699.OrderTransfer
import all Erdos699.OrderTransfer
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Keeping the exact total number of orders

Round down the available and requested transfers separately. If any
transfer is requested then at least one site donates nothing, and the
same argument works with the roles reversed. Taking the smaller rounded
total therefore loses at most one order per site except one, even though
we round on both sides. The loss is charged to the guaranteed marginal
gain L, not to the upper bound M.
-/

@[expose] public section
namespace Erdos699.OrderTransfer
open Finset

set_option maxHeartbeats 2000000

variable {ι : Type*}

private theorem floor_cap (s : Finset ι) (f g : ι → ℕ) {M : ℕ} (hM : 0 < M)
    (hdis : ∀ i ∈ s, g i ≠ 0 → f i = 0) :
    min (∑ i ∈ s, f i) (∑ i ∈ s, g i) ≤
      M * ((∑ i ∈ s, f i / M) + (s.card - 1)) := by
  classical
  by_cases hg : ∀ i ∈ s, g i = 0
  · rw [sum_eq_zero hg, min_eq_right (Nat.zero_le _)]
    exact Nat.zero_le _
  push Not at hg
  obtain ⟨a,ha,hga⟩ := hg
  have h := sum_le_sum (s:=s.erase a) (fun i _ =>
    show f i ≤ M * (f i / M) + M by
      have := Nat.mod_add_div (f i) M
      have := Nat.mod_lt (f i) hM
      omega)
  rw [sum_add_distrib, ← Finset.mul_sum, sum_const, Nat.nsmul_eq_mul,
    card_erase_of_mem ha] at h
  apply (min_le_left _ _).trans
  rw [← add_sum_erase s f ha, ← add_sum_erase s (fun i => f i / M) ha,
    hdis a ha hga, Nat.zero_div, zero_add, zero_add, mul_add, mul_comm M (s.card-1)]
  exact h

/-- At most h orders per site on average, with a bounded additive loss
in the earned value. No nonemptiness or strict positivity of L is needed. -/
theorem exact_budget {M L : ℕ} (s : Finset ι) (x y : ι → ℕ) (h : ℕ)
    (hM : 0 < M) (hlm : L ≤ M)
    (hd : ∀ i ∈ s, y i < x i → x i ≤ M) (hr : ∀ i ∈ s, x i < y i → L ≤ x i) :
    ∃ K : ι → ℕ, (∑ i ∈ s, K i) ≤ s.card * h ∧
      h * ((M-L) * (∑ i ∈ s, min (x i) (y i)) +
        L * min (∑ i ∈ s, x i) (∑ i ∈ s, y i)) ≤
          M * ((∑ i ∈ s, min (K i * x i) (h * y i)) + (s.card-1)*L) := by
  let f := fun i => h*(x i-y i)
  let g := fun i => h*(y i-x i)
  let z := min (∑ i ∈ s, f i / M) (∑ i ∈ s, g i / M)
  let Z := min (∑ i ∈ s, f i) (∑ i ∈ s, g i)
  obtain ⟨j,hj,hs⟩ := split_mass s (fun i => g i / M) (z:=z) (min_le_right _ _)
  let K := fun i => h - f i / M + j i
  refine ⟨K,?_,?_⟩
  · have hb (i : ι) (hi : i ∈ s) : K i + f i / M = h + j i := by
      have hf : f i / M ≤ h := by
        apply Nat.le_of_mul_le_mul_left _ hM
        apply (Nat.mul_div_le _ _).trans
        rw [mul_comm M h]
        exact Nat.mul_le_mul_left h (by have := hd i hi; omega)
      unfold K
      omega
    have ht := sum_congr (s₂:=s) rfl hb
    rw [sum_add_distrib, sum_add_distrib (f:=fun _ => h), hs, sum_const, Nat.nsmul_eq_mul] at ht
    have hz : z ≤ ∑ i ∈ s, f i / M := min_le_left _ _
    omega
  · have hz : Z ≤ M * (z + (s.card-1)) := by
      have ha : Z ≤ M * ((∑ i ∈ s, f i / M) + (s.card-1)) := by
        apply floor_cap s f g hM
        intro i _ hn
        by_cases hxy : x i ≤ y i
        · simp [f,Nat.sub_eq_zero_of_le hxy]
        · exact (hn (by simp [g,Nat.sub_eq_zero_of_le (le_of_not_ge hxy)])).elim
      have hb : Z ≤ M * ((∑ i ∈ s, g i / M) + (s.card-1)) := by
        unfold Z
        rw [min_comm]
        apply floor_cap s g f hM
        intro i _ hn
        by_cases hxy : y i ≤ x i
        · simp [g,Nat.sub_eq_zero_of_le hxy]
        · exact (hn (by simp [f,Nat.sub_eq_zero_of_le (le_of_not_ge hxy)])).elim
      unfold z
      rcases le_total (∑ i ∈ s, f i / M) (∑ i ∈ s, g i / M) with he | he
      · rwa [min_eq_left he]
      · rwa [min_eq_right he]
    have hk (i : ι) : units M h (x i) (y i) (M*j i) ≤ M*K i := by
      unfold units K
      rw [mul_add, Nat.mul_sub M h]
      exact Nat.add_le_add_right (Nat.sub_le_sub_left (Nat.mul_div_le _ _) _) _
    have hrec (i : ι) (hi : i ∈ s) : M*j i ≤ h*(y i-x i) :=
      (Nat.mul_le_mul_left M (hj i hi)).trans (Nat.mul_div_le _ _)
    have hp := Finset.sum_le_sum (s:=s)
      (fun i hi => earn (hd i hi) (hr i hi) hlm (hrec i hi) (hk i))
    simp only [sum_add_distrib, ← Finset.mul_sum, hs] at hp
    have hx := surplus s x y h
    have hy := surplus s y x h
    simp_rw [min_comm (y _) (x _)] at hy
    let C := ∑ i ∈ s, min (x i) (y i)
    have ht : h*C + Z = h * min (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
      rw [(show Monotone (h * ·) from fun _ _ => Nat.mul_le_mul_left h).map_min]
      unfold Z C f g
      omega
    have he : h*((M-L)*C + L*min (∑ i ∈ s, x i) (∑ i ∈ s, y i)) =
        M*(h*C) + L*Z := by
      rw [mul_add h, mul_left_comm h L, ← ht, ← Nat.sub_add_cancel hlm]
      rw [Nat.add_sub_cancel]
      ring
    rw [he]
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left L hz) _).trans
    rw [mul_add M z, mul_add L, ← add_assoc, mul_add M,
      mul_left_comm L M (s.card-1), mul_comm L (s.card-1)]
    exact Nat.add_le_add_right hp _

end Erdos699.OrderTransfer
