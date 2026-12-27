module
public import Erdos699.EightEarlyAPFactor
import all Erdos699.EightEarlyAPFactor

/-!
# Two nonnegative half-integer upper parameters
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.AP.Interval.Reverse
open Erdos699.Seven.Four Polynomial Finset
set_option Elab.async false
set_option maxHeartbeats 1500000

private theorem drop {p e A j i : ℕ} (hp : p.Prime) (hQ : p^e%2=1)
    (hQ1 : 1 < p^e) (hc : ∃ c, A+(p^e+1)/2=p^e*c+j) (hi : j < i%p^e) :
    (p:ℤ) ∣ (half_int A i).choose := by
  obtain ⟨c,hc⟩ := hc
  by_cases hc0 : c = 0
  · rw [hc0,mul_zero,zero_add] at hc
    let v := p^e/2
    have hv : 1 ≤ v := by unfold v;omega
    have ha : -half v - 1 = -half (v+1) := by unfold half; push_cast;ring
    have ht : 2 * -half v = (p^e:ℕ)*(((-1):ℤ):ℚ) := by
      have hx : 2*(v:ℚ)+1=(p^e:ℕ) := by exact_mod_cast (show 2*v+1=p^e by unfold v; omega)
      unfold half
      push_cast at hx ⊢
      linarith
    obtain ⟨z,hz,hz'⟩ := shift hp (neg_int hv) (by rw [ha];exact neg_int (by omega))
      ht _ i hi
    have he : -half v + (j:ℚ) = half A := by
      have hj : (j:ℚ) = A+v+1 := by exact_mod_cast (show j=A+v+1 by unfold v;omega)
      unfold half
      linarith
    rw [he,← (half_int A i).choose_spec] at hz'
    rwa [← Int.cast_injective hz']
  · let L := p^e*c-(p^e+1)/2
    have hc' := Nat.mul_le_mul_left (p^e) (show 1 ≤ c by omega)
    rw [mul_one] at hc'
    have hd : 2*L+1=p^e*(2*c-1) := by
      rw [Nat.mul_sub (p^e) (2*c) 1,mul_left_comm (p^e) 2,mul_one]
      unfold L
      omega
    exact left hp ⟨_,hd⟩ (by unfold L;omega) (by unfold L;omega) (by unfold L;omega)

theorem scaled_eval {p e A D j l i : ℕ} (hp : p.Prime) (hQ : p^e%2=1)
    (hQ1 : 1 < p^e) (hc : ∃ c, A+(p^e+1)/2=p^e*c+j)
    (hd : ∃ c, D+(p^e+1)/2=p^e*c+l) (hi : j+l < i%p^e) (Y : ℤ) :
    ∃ x : ℤ, (p:ℤ) ∣ x ∧
      (x:ℚ) = 4^i * (F (half A) (half D) i).eval (((Y:ℚ)-1)/4) := by
  let f : ℕ → ℤ := fun r => (half_int A r).choose * (half_int D (i-r)).choose * Y^r
  refine ⟨∑ r ∈ range (i+1), f r,Finset.dvd_sum ?_,?_⟩
  · intro r hr
    have hh : r ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hm : i%p^e ≤ r%p^e+(i-r)%p^e := by
      conv_lhs => rw [← Nat.add_sub_of_le hh,Nat.add_mod]
      exact Nat.mod_le _ _
    refine dvd_mul_of_dvd_left ?_ _
    by_cases hu : j < r%p^e
    · exact dvd_mul_of_dvd_left (drop hp hQ hQ1 hc hu) _
    · exact dvd_mul_of_dvd_right (drop hp hQ hQ1 hd (by omega)) _
  · rw [Int.cast_sum,F,eval_finsetSum,Finset.mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hh : r ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [eval_mul,eval_C,eval_pow,line,eval_add,eval_one,eval_mul,eval_C,eval_X]
    simp only [f,Int.cast_mul,Int.cast_pow,(half_int A r).choose_spec,
      (half_int D (i-r)).choose_spec]
    rw [show (4:ℚ)^i = 4^r*4^(i-r) by rw [← pow_add,Nat.add_sub_of_le hh],
      show 1 + 4 * (((Y:ℚ) - 1) / 4) = Y by ring]
    ring

theorem scaled_other {p e A D j l i : ℕ} (hp : p.Prime) (hQ : p^e%2=1)
    (hQ1 : 1 < p^e) (hc : ∃ c, A+(p^e+1)/2=p^e*c+j)
    (hd : ∃ c, D+(p^e+1)/2=p^e*c+l) (hi : j+l < i%p^e) (Y : ℤ) :
    ∃ x : ℤ, (p:ℤ) ∣ x ∧
      (x:ℚ) = 4^i * (F (half D) (half A) i).eval (((Y:ℚ)-1)/4) := by
  let f : ℕ → ℤ := fun r => (half_int D r).choose * (half_int A (i-r)).choose * Y^r
  refine ⟨∑ r ∈ range (i+1), f r,Finset.dvd_sum ?_,?_⟩
  · intro r hr
    have hh : r ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hm : i%p^e ≤ r%p^e+(i-r)%p^e := by
      conv_lhs => rw [← Nat.add_sub_of_le hh,Nat.add_mod]
      exact Nat.mod_le _ _
    refine dvd_mul_of_dvd_left ?_ _
    by_cases hu : l < r%p^e
    · exact dvd_mul_of_dvd_left (drop hp hQ hQ1 hd hu) _
    · exact dvd_mul_of_dvd_right (drop hp hQ hQ1 hc (by omega)) _
  · rw [Int.cast_sum,F,eval_finsetSum,Finset.mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hh : r ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [eval_mul,eval_C,eval_pow,line,eval_add,eval_one,eval_mul,eval_C,eval_X]
    simp only [f,Int.cast_mul,Int.cast_pow,(half_int D r).choose_spec,
      (half_int A (i-r)).choose_spec]
    rw [show (4:ℚ)^i = 4^r*4^(i-r) by rw [← pow_add,Nat.add_sub_of_le hh],
      show 1 + 4 * (((Y:ℚ) - 1) / 4) = Y by ring]
    ring

end Erdos699.Peaks.Eight.AP.Interval.Reverse
