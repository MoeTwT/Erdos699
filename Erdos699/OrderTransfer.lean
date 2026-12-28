module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Redistributing integer orders under a total budget

At site i an order k earns min (k xᵢ) (h yᵢ). A donor can give up
h (xᵢ − yᵢ) units at scale M without losing value. At a recipient
each such unit earns at least L. Only the donors need an upper bound,
and only the recipients need a lower bound. Rounding the orders up
costs strictly less than one order per site on a nonempty set.
-/

@[expose] public section
namespace Erdos699.OrderTransfer
open Finset

set_option maxHeartbeats 2000000

variable {ι : Type*}

private theorem split_mass (s : Finset ι) (f : ι → ℕ) {z : ℕ} (hz : z ≤ ∑ i ∈ s, f i) :
    ∃ j : ι → ℕ, (∀ i ∈ s, j i ≤ f i) ∧ ∑ i ∈ s, j i = z := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty =>
    simp only [sum_empty, Nat.le_zero] at hz
    exact ⟨fun _ => 0, by simp, by simp [hz]⟩
  | @insert a s ha ih =>
    rw [sum_insert ha] at hz
    obtain ⟨j,hj,hs⟩ := ih (z:=z-f a) (by omega)
    refine ⟨fun i => if i = a then min z (f a) else j i, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simp
      · dsimp only
        rw [ite_eq_right (ne_of_mem_of_not_mem hi ha)]
        exact hj i hi
    · rw [sum_insert ha, ite_eq_left rfl, sum_congr (s₂:=s) (g:=j) rfl
        (fun i hi => ite_eq_right (ne_of_mem_of_not_mem hi ha)), hs]
      omega

private def units (M h x y j : ℕ) := M*h - h*(x-y) + j

private theorem balance (M h x y j : ℕ) (hd : y < x → x ≤ M) :
    units M h x y j + h*(x-y) = M*h+j := by
  have he := Nat.mul_le_mul_left h (show x-y ≤ M by omega)
  rw [mul_comm h M] at he
  unfold units
  omega

private theorem earn {M L h x y j k : ℕ} (hd : y < x → x ≤ M)
    (hr : x < y → L ≤ x) (hlm : L ≤ M) (hj : j ≤ h*(y-x)) (hk : units M h x y j ≤ M*k) :
    M*(h*min x y) + L*j ≤ M*min (k*x) (h*y) := by
  rw [show M * min (k*x) (h*y) = min (M*(k*x)) (M*(h*y)) from (show Monotone (M * ·) from fun _ _ => Nat.mul_le_mul_left M).map_min]
  rcases le_or_gt x y with hxy | hxy
  · have hj' : L*j ≤ j*x := by
      rw [mul_comm L]
      rcases eq_or_lt_of_le hxy with rfl | h₀
      · simp at hj
        simp [hj]
      · exact Nat.mul_le_mul_left _ (hr h₀)
    rw [min_eq_left hxy]
    simp only [units, Nat.sub_eq_zero_of_le hxy, mul_zero, Nat.sub_zero] at hk
    refine le_min ?_ ?_
    · have hv := Nat.mul_le_mul_right x hk
      rw [add_mul, mul_assoc, mul_assoc M k] at hv
      omega
    · have hl := hlm
      have hv := Nat.mul_le_mul hl hj
      rw [Nat.mul_sub, Nat.mul_sub] at hv
      have hw := Nat.mul_le_mul_left M (Nat.mul_le_mul_left h hxy)
      omega
  · have hx := hd hxy
    simp only [Nat.sub_eq_zero_of_le hxy.le, mul_zero, Nat.le_zero] at hj
    rw [hj, mul_zero, add_zero, min_eq_right hxy.le]
    refine le_min ?_ le_rfl
    have hv := Nat.mul_le_mul_right x hk
    have hb := balance M h x y j hd
    have hw := Nat.mul_le_mul_left (h*(x-y)) hx
    have hz := congrArg (· * x) hb
    rw [hj, add_zero, add_mul, mul_assoc M h] at hz
    rw [hj, mul_assoc M k] at hv
    rw [mul_comm _ M, Nat.mul_sub h, Nat.mul_sub M] at hw
    rw [Nat.mul_sub h] at hz
    have hle := Nat.mul_le_mul_left M (Nat.mul_le_mul_left h hxy.le)
    omega

private theorem ceiling (a : ℕ) {M : ℕ} (hM : 0 < M) :
    a ≤ M*((a+M-1)/M) ∧ M*((a+M-1)/M) < a+M := by
  have h := Nat.mod_add_div (a+M-1) M
  have ht := Nat.mod_lt (a+M-1) hM
  omega

private theorem surplus (s : Finset ι) (x y : ι → ℕ) (h : ℕ) :
    h * (∑ i ∈ s, min (x i) (y i)) + (∑ i ∈ s, h*(x i-y i)) = h * ∑ i ∈ s, x i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_add]
  exact congrArg (h * ·) (by omega)

/-- A lower bound under a uniform cap on the sum of the orders.
The lower bound L is needed only on the receiving sites. -/
theorem redistribute {M L : ℕ} (s : Finset ι) (x y : ι → ℕ) (h : ℕ)
    (hM : 0 < M) (hlm : L ≤ M)
    (hd : ∀ i ∈ s, y i < x i → x i ≤ M) (hr : ∀ i ∈ s, x i < y i → L ≤ x i) :
    ∃ K : ι → ℕ, (∑ i ∈ s, K i) ≤ s.card * h + (s.card - 1) ∧
      h * ((M-L) * (∑ i ∈ s, min (x i) (y i)) +
        L * min (∑ i ∈ s, x i) (∑ i ∈ s, y i)) ≤
          M * ∑ i ∈ s, min (K i * x i) (h * y i) := by
  let z := min (∑ i ∈ s, h*(x i-y i)) (∑ i ∈ s, h*(y i-x i))
  obtain ⟨j,hj,hs⟩ := split_mass s (fun i => h*(y i-x i)) (z:=z) (min_le_right _ _)
  let w := fun i => units M h (x i) (y i) (j i)
  let K := fun i => (w i+M-1)/M
  have hK (i : ι) : w i ≤ M*K i ∧ M*K i < w i+M := ceiling _ hM
  refine ⟨K,?_,?_⟩
  · rcases s.eq_empty_or_nonempty with rfl | hn
    · simp
    have hv := sum_congr (s₂:=s) rfl (fun i hi => balance M h (x i) (y i) (j i) (hd i hi))
    rw [sum_add_distrib,sum_add_distrib,hs,sum_const,Nat.nsmul_eq_mul] at hv
    have hz : z ≤ ∑ i ∈ s, h*(x i-y i) := min_le_left _ _
    have hu : ∑ i ∈ s, w i ≤ s.card*(M*h) := by unfold w; omega
    have ht := Finset.sum_lt_sum_of_nonempty hn (fun i _ => (hK i).2)
    rw [← Finset.mul_sum, sum_add_distrib, sum_const, Nat.nsmul_eq_mul] at ht
    have hlt : (∑ i ∈ s, K i) < s.card*h + s.card := by
      apply (Nat.mul_lt_mul_left hM).mp
      refine ht.trans_le ((Nat.add_le_add_right hu _).trans_eq ?_)
      ring
    omega
  · have hp := Finset.sum_le_sum (s:=s)
      (fun i hi => earn (hd i hi) (hr i hi) hlm (hj i hi) (hK i).1)
    rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hs,
      ← Finset.mul_sum] at hp
    have hx := surplus s x y h
    have hy := surplus s y x h
    simp_rw [min_comm (y _) (x _)] at hy
    let C := ∑ i ∈ s, min (x i) (y i)
    have hz : h*C + z = h * min (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
      rw [(show Monotone (h * ·) from fun _ _ => Nat.mul_le_mul_left h).map_min]
      unfold z C
      omega
    refine le_trans (le_of_eq ?_) hp
    change h*((M-L)*C + L*_) = M*(h*C) + L*z
    rw [mul_add h, mul_left_comm h L, ← hz, ← Nat.sub_add_cancel hlm]
    rw [Nat.add_sub_cancel]
    ring

end Erdos699.OrderTransfer
