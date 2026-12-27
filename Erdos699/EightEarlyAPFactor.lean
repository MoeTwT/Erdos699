module

public import Erdos699.EightAPForms
public import Erdos699.SevenPrimeMass

/-!
# A common divisor for half-integral Padé forms

For an odd prime power Q in a suitable interval, both upper parameters
have small nonnegative residues modulo Q. Each product of coefficients
then has at least one factor divisible by the underlying prime.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Four Polynomial Finset

set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem base {p e i : ℕ} {c : ℤ} {a : ℚ}
    (hp : p.Prime) (ha : IntBin a) (hb : IntBin (a-1))
    (he : 2*a = (p^e:ℕ)*(c:ℚ)) (hi0 : 0 < i%p^e) :
    ∃ z : ℤ, (p:ℤ) ∣ z ∧ (z:ℚ) = Ring.choose a i * 4^i := by
  have hi := hi0.trans_le (Nat.mod_le i (p^e))
  obtain ⟨z,hz⟩ := ha i
  obtain ⟨w,hw⟩ := hb (i-1)
  refine ⟨z,?_,hz⟩
  have h : (i:ℤ)*z = (p^e:ℕ)*(2*c*w) := by
    have ht := Ring.choose_smul_choose a (show 1 ≤ i from hi)
    rw [Nat.choose_one_right,nsmul_eq_mul,Ring.choose_one_right,Nat.cast_one] at ht
    have hx : (i:ℚ)*z = (p^e:ℕ)*(2*(c:ℚ)*w) := by
      rw [hz,hw,← mul_assoc,ht,show (4:ℚ)^i = 4^(i-1)*4 by
        rw [← pow_succ,Nat.sub_add_cancel hi]]
      linear_combination 2 * (Ring.choose (a-1) (i-1) * (4:ℚ)^(i-1)) * he
    exact_mod_cast hx
  by_contra hn
  have hh : (p:ℤ)^e ∣ (i:ℤ)*z := ⟨2*c*w,by simpa only [Nat.cast_pow] using h⟩
  have hq' := (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right e hn hh
  have hd : p^e ∣ i := by exact_mod_cast hq'
  exact hi0.ne' (Nat.mod_eq_zero_of_dvd hd)

private theorem shift {p e : ℕ} {c : ℤ} {a : ℚ}
    (hp : p.Prime) (ha : IntBin a) (hb : IntBin (a-1))
    (he : 2*a = (p^e:ℕ)*(c:ℚ)) (u i : ℕ) (hi : u < i%p^e) :
    ∃ z : ℤ, (p:ℤ) ∣ z ∧ (z:ℚ) = Ring.choose (a+u) i * 4^i := by
  induction u generalizing i with
  | zero =>
    rw [Nat.cast_zero,add_zero]
    exact base hp ha hb he hi
  | succ u ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      have hle : (i+1)%p^e ≤ i%p^e+1 := by
        rw [Nat.add_mod]
        exact (Nat.mod_le _ _).trans (Nat.add_le_add_left (Nat.mod_le 1 _) _)
      obtain ⟨b,hb,hb'⟩ := ih i (by omega)
      obtain ⟨d,hd,hd'⟩ := ih (i+1) (by omega)
      refine ⟨4*b+d,dvd_add (dvd_mul_of_dvd_right hb _) hd,?_⟩
      push_cast
      rw [hb',hd',← add_assoc a,Ring.choose_succ_succ,pow_succ]
      ring

private theorem left {A p e i j : ℕ} (hp : p.Prime)
    (hc : ∃ c, 2*j+1=p^e*c) (hj : 1 ≤ j) (hA : j ≤ A) (hi : A-j < i%p^e) :
    (p:ℤ) ∣ (half_int A i).choose := by
  obtain ⟨c,hc⟩ := hc
  have ha : half j - 1 = half (j-1) := by
    unfold half
    rw [Nat.cast_sub hj]
    ring
  have ht : 2 * half j = (p^e:ℕ)*((c:ℤ):ℚ) := by
    unfold half
    have hx : 2*(j:ℚ)+1=(p^e:ℕ)*(c:ℚ) := by exact_mod_cast hc
    push_cast at hx ⊢
    linarith
  obtain ⟨z,hz,hz'⟩ := shift hp (half_int j) (by rw [ha];exact half_int _) ht _ i hi
  have he : half j + ((A-j:ℕ):ℚ) = half A := by
    unfold half
    rw [Nat.cast_sub hA]
    ring
  rw [he,← (half_int A i).choose_spec] at hz'
  rwa [← Int.cast_injective hz']

private theorem right {D p e i j : ℕ} (hp : p.Prime) (hD : 1 ≤ D)
    (hc : ∃ c, 2*j+1=p^e*c) (hj : D ≤ j) (hi : j-D < i%p^e) :
    (p:ℤ) ∣ (neg_int hD i).choose := by
  obtain ⟨c,hc⟩ := hc
  have ha : -half j - 1 = -half (j+1) := by unfold half; push_cast;ring
  have ht : 2 * -half j = (p^e:ℕ)*((-(c:ℤ)):ℚ) := by
    have hx : 2*(j:ℚ)+1=(p^e:ℕ)*(c:ℚ) := by exact_mod_cast hc
    unfold half
    push_cast at hx ⊢
    linarith
  obtain ⟨z,hz,hz'⟩ := shift hp (neg_int (hD.trans hj)) (by rw [ha];exact neg_int (by omega))
    ht _ i hi
  have he : -half j + ((j-D:ℕ):ℚ) = -half D := by
    unfold half
    rw [Nat.cast_sub hj]
    ring
  rw [he,← (neg_int hD i).choose_spec] at hz'
  rwa [← Int.cast_injective hz']

theorem scaled_eval {p e A D j l i : ℕ} (hp : p.Prime) (hD : 1 ≤ D)
    (hc : ∃ c, 2*j+1=p^e*c) (hd : ∃ c, 2*l+1=p^e*c) (hj : 1 ≤ j) (hA : j ≤ A)
    (hl : D ≤ l) (hi : A-j+(l-D) < i%p^e) (Y : ℤ) :
    ∃ x : ℤ, (p:ℤ) ∣ x ∧
      (x:ℚ) = 4^i * (F (half A) (-half D) i).eval (((Y:ℚ)-1)/4) := by
  let f : ℕ → ℤ := fun r => (half_int A r).choose * (neg_int hD (i-r)).choose * Y^r
  refine ⟨∑ r ∈ range (i+1), f r,Finset.dvd_sum ?_,?_⟩
  · intro r hr
    have hh : r ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hm : i%p^e ≤ r%p^e+(i-r)%p^e := by
      conv_lhs => rw [← Nat.add_sub_of_le hh,Nat.add_mod]
      exact Nat.mod_le _ _
    refine dvd_mul_of_dvd_left ?_ _
    by_cases hu : A-j < r%p^e
    · exact dvd_mul_of_dvd_left (left hp hc hj hA hu) _
    · exact dvd_mul_of_dvd_right (right hp hD hd hl (by omega)) _
  · rw [Int.cast_sum,F,eval_finsetSum,Finset.mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hh : r ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [eval_mul,eval_C,eval_pow,line,eval_add,eval_one,eval_mul,eval_C,eval_X]
    simp only [f,Int.cast_mul,Int.cast_pow,(half_int A r).choose_spec,
      (neg_int hD (i-r)).choose_spec]
    rw [show (4:ℚ)^i = 4^r*4^(i-r) by rw [← pow_add,Nat.add_sub_of_le hh],
      show 1 + 4 * (((Y:ℚ) - 1) / 4) = Y by ring]
    ring

theorem scaled_other {p e A D j l i : ℕ} (hp : p.Prime) (hD : 1 ≤ D)
    (hc : ∃ c, 2*j+1=p^e*c) (hd : ∃ c, 2*l+1=p^e*c) (hj : 1 ≤ j) (hA : j ≤ A)
    (hl : D ≤ l) (hi : A-j+(l-D) < i%p^e) (Y : ℤ) :
    ∃ x : ℤ, (p:ℤ) ∣ x ∧
      (x:ℚ) = 4^i * (F (-half D) (half A) i).eval (((Y:ℚ)-1)/4) := by
  let f : ℕ → ℤ := fun r => (neg_int hD r).choose * (half_int A (i-r)).choose * Y^r
  refine ⟨∑ r ∈ range (i+1), f r,Finset.dvd_sum ?_,?_⟩
  · intro r hr
    have hh : r ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hm : i%p^e ≤ r%p^e+(i-r)%p^e := by
      conv_lhs => rw [← Nat.add_sub_of_le hh,Nat.add_mod]
      exact Nat.mod_le _ _
    refine dvd_mul_of_dvd_left ?_ _
    by_cases hu : l-D < r%p^e
    · exact dvd_mul_of_dvd_left (right hp hD hd hl hu) _
    · exact dvd_mul_of_dvd_right (left hp hc hj hA (by omega)) _
  · rw [Int.cast_sum,F,eval_finsetSum,Finset.mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hh : r ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [eval_mul,eval_C,eval_pow,line,eval_add,eval_one,eval_mul,eval_C,eval_X]
    simp only [f,Int.cast_mul,Int.cast_pow,(neg_int hD r).choose_spec,
      (half_int A (i-r)).choose_spec]
    rw [show (4:ℚ)^i = 4^r*4^(i-r) by rw [← pow_add,Nat.add_sub_of_le hh],
      show 1 + 4 * (((Y:ℚ) - 1) / 4) = Y by ring]
    ring

open Erdos699.Seven.Analytic

private theorem large_remainder {b Q : ℕ} (hQ : 1 < Q)
    (hc : doubleCarry b (2*b) (3*b) Q = 1) : 5*Q ≤ 6*(b%Q) := by
  unfold doubleCarry at hc
  split at hc
  next hi =>
    have hl := (Nat.mul_le_mul_left Q hi).trans (Nat.mul_div_le _ _)
    simp only [mul_add] at hl
    have h0 := Nat.mod_lt b (by omega : 0 < Q)
    have h1 := Nat.mod_lt (2*b) (by omega : 0 < Q)
    have h2 := Nat.mod_lt (3*b) (by omega : 0 < Q)
    have hx := Nat.mod_add_div b Q
    have hy := Nat.mod_add_div (2*b) Q
    have hz := Nat.mod_add_div (3*b) Q
    have h3 : (2*b)%Q = (2*(b%Q))%Q := by rw [Nat.mul_mod_mod]
    have h4 : (3*b)%Q = (3*(b%Q))%Q := by rw [Nat.mul_mod_mod]
    have ha : (2*(b%Q))%Q = 2*(b%Q) ∨ (2*(b%Q))%Q = 2*(b%Q)-Q := by
      rcases lt_or_ge (2*(b%Q)) Q with h|h
      · exact Or.inl (Nat.mod_eq_of_lt h)
      · exact Or.inr ((Nat.mod_eq_sub_mod h).trans (Nat.mod_eq_of_lt (by omega)))
    have hb : (3*(b%Q))%Q = 3*(b%Q) ∨ (3*(b%Q))%Q = 3*(b%Q)-Q ∨
        (3*(b%Q))%Q = 3*(b%Q)-2*Q := by
      rcases lt_or_ge (3*(b%Q)) Q with h|h
      · exact Or.inl (Nat.mod_eq_of_lt h)
      rw [Nat.mod_eq_sub_mod h]
      rcases lt_or_ge (3*(b%Q)-Q) Q with h'|h'
      · exact Or.inr (Or.inl (Nat.mod_eq_of_lt h'))
      · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega : 3*(b%Q)-Q-Q < Q)]
        omega
    rcases ha with ha|ha
    · rw [h3,ha] at h1
      omega
    · rcases hb with hb|hb|hb
      all_goals
        have hy' := Nat.mod_le (2*(b%Q)) Q
        have hz' := Nat.mod_le (3*(b%Q)) Q
        omega
  · omega

theorem residue {b Q A D i : ℕ} (hQ : 1 < Q) (hod : Q%2 = 1) (hD : 1 ≤ D)
    (he : A = 3*b+D) (hL : 2*D < Q)
    (hc : doubleCarry b (2*b) (3*b) Q = 1) (hn : ¬Q ∣ b+1)
    (hi : i = b ∨ i = b+1 ∨ i = 2*b ∨ i+1 = 2*b) :
    ∃ j l : ℕ, (∃ c, 2*j+1=Q*c) ∧ (∃ c, 2*l+1=Q*c) ∧ 1 ≤ j ∧ j ≤ A ∧
      D ≤ l ∧ A-j+(l-D) < i%Q := by
  have hr := large_remainder hQ hc
  have hd := Nat.mod_add_div b Q
  have hm := Nat.mod_lt b (by omega : 0 < Q)
  have hn' : b%Q+1 < Q := by
    by_contra he'
    apply hn
    exact ⟨b/Q+1,by rw [Nat.mul_add,Nat.mul_one];omega⟩
  let j := 3*(Q*(b/Q))+(5*Q-1)/2
  let l := (Q-1)/2
  have hmod : i%Q = b%Q ∨ i%Q = b%Q+1 ∨ i%Q = 2*(b%Q)-Q ∨ i%Q = 2*(b%Q)-Q-1 := by
    rcases hi with rfl|rfl|rfl|hi
    · exact Or.inl rfl
    · rw [Nat.add_mod,Nat.mod_eq_of_lt hQ,Nat.mod_eq_of_lt hn']
      omega
    · rw [← Nat.mul_mod_mod,Nat.mod_eq_sub_mod (by omega : Q ≤ 2*(b%Q)),
        Nat.mod_eq_of_lt (by omega : 2*(b%Q)-Q < Q)]
      omega
    · have h0 : i = 2*(b%Q)-Q-1+Q*(2*(b/Q)+1) := by
        rw [Nat.mul_add,Nat.mul_one,mul_left_comm Q]
        omega
      rw [h0,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 2*(b%Q)-Q-1 < Q)]
      omega
  refine ⟨j,l,⟨6*(b/Q)+5,?_⟩,⟨1,?_⟩,?_,?_,?_,?_⟩
  · unfold j
    rw [Nat.mul_add Q,mul_left_comm Q]
    omega
  · unfold l;omega
  all_goals
    simp only [j,l]
    omega

end Erdos699.Peaks.Eight.AP.Interval
