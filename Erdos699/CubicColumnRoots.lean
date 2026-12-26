module

public import Erdos699.CubicValuation

/-!
# Two excluded differences between cubic columns

Take a signed difference u so the proposed identity reads
u(u−1) = 2(n−1). The column congruences give divisibility of 24x
by each of the consecutive integers u−1 and u−2. Their product is
2(n−u), so 12x = (n−u)a for a small positive integer a. Substitution
back into the quadratic congruence bounds the absolute difference by 216.
-/

@[expose] public section
namespace Erdos699I3

private theorem column_factor {n x u : ℤ} (hr : u*(u-1) = 2*(n-1))
    (hx : n-1 ∣ 3*(x*(x-1))) (hy : n-1 ∣ 3*((x+u)*(x+u-1)))
    (hx' : n-2 ∣ x*(x-1)*(x-2)) (hy' : n-2 ∣ (x+u)*(x+u-1)*(x+u-2)) :
    n-u ∣ 12*x := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨c,hc⟩ := hx'
  obtain ⟨d,hd⟩ := hy'
  have h₁ : u-1 ∣ 24*x := by
    refine ⟨2*(u*(b-a)-6*(2*x+u)), ?_⟩
    linear_combination 4*(hb-ha) - 2*(b-a)*hr
  have hr' : (u-2)*(u+1) = 2*(n-2) := by linear_combination hr
  have hsq : u-2 ∣ 12*x^2 := by
    refine ⟨(u+1)*(d-c)-2*(3*x^2+3*x*u+u^2-u), ?_⟩
    linear_combination 2*(hd-hc) - (d-c)*hr'
  have h₂ : u-2 ∣ 24*x := by
    obtain ⟨w,hw⟩ := hsq
    refine ⟨6*(u+1)*c-(x-3)*w, ?_⟩
    linear_combination 12*hc - 6*c*hr' - (x-3)*hw
  obtain ⟨e,he⟩ := h₁
  obtain ⟨f,hf⟩ := h₂
  refine ⟨f-e, ?_⟩
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  linear_combination (u-1)*hf - (u-2)*he + (f-e)*hr

private theorem column_small_divisor {n x u a : ℤ} (hr : u*(u-1) = 2*(n-1))
    (hu : u-1 ≠ 0) (hx : n-1 ∣ 3*(x*(x-1))) (ha : 12*x = (n-u)*a) :
    u ∣ 6*a*(12-a) := by
  obtain ⟨b,hb⟩ := hx
  have he : 6*a*(12-12*x) = u*(144*b-3*a*(12*x-12)) := by
    apply mul_left_cancel₀ hu
    linear_combination 288*hb - 6*(12*x-12)*ha - (144*b-3*a*(12*x-12))*hr
  refine ⟨144*b-3*a*(12*x-12)+3*a^2*(u-3), ?_⟩
  linear_combination he + 6*a*ha - 3*a^2*hr

private theorem column_signed {n x y : ℤ} (hn : 2^18 ≤ n) (hp : 0 < x)
    (hxy : x+y ≤ n) (hx : n-1 ∣ 3*(x*(x-1))) (hy : n-1 ∣ 3*(y*(y-1)))
    (hx' : n-2 ∣ x*(x-1)*(x-2)) (hy' : n-2 ∣ y*(y-1)*(y-2)) :
    (y-x)*(y-x-1) ≠ 2*(n-1) := by
  intro hr
  let u := y-x
  change u*(u-1) = 2*(n-1) at hr
  have hu : u-1 ≠ 0 := by
    intro h
    rw [h,mul_zero] at hr
    omega
  have he : x+u = y := by unfold u; omega
  obtain ⟨a,ha⟩ := column_factor (x := x) hr hx (by rwa [he]) hx' (by rwa [he])
  have hpos : 0 < n-u := by omega
  have ha₀ : 0 < a := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hpos.le h
    omega
  have ha₁ : a ≤ 6 := by
    apply le_of_mul_le_mul_left _ hpos
    omega
  have hd := column_small_divisor hr hu hx ha
  have hval : 0 < 6*a*(12-a) := mul_pos (by positivity) (by omega)
  have hu₁ := Int.le_of_dvd hval hd
  have hu₂ := Int.le_of_dvd hval (neg_dvd.mpr hd)
  have hbound : 6*a*(12-a) ≤ 216 := by nlinarith only [sq_nonneg (a-6)]
  have hs := mul_nonneg (show 0 ≤ u+216 by omega) (show 0 ≤ 216-u by omega)
  nlinarith only [hr, hn, hs, hu₂, hbound]

theorem column_roots {n j k : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hgj : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hk : 3 < k) (hkn : 2*k ≤ n)
    (hgk : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose k) → p = 2)
    (hjk : j < k) :
    (k-j)*(k-j+1) ≠ 2*(n-1) ∧ (k-j)*(k-j-1) ≠ 2*(n-1) := by
  have hn := Nat.le_of_dvd (show 0 < n by omega) (i3_two_power hj hjn hgj)
  obtain ⟨-, -, hj₁, hj₂⟩ := i3_constraints hj hjn hgj
  obtain ⟨-, -, hk₁, hk₂⟩ := i3_constraints hk hkn hgk
  have hj₃ := (Nat.dvd_mul_left (n-2) (n-1)).trans hj₂
  have hk₃ := (Nat.dvd_mul_left (n-2) (n-1)).trans hk₂
  zify [show 2 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ j by omega,
    show 1 ≤ j by omega, show 2 ≤ k by omega, show 1 ≤ k by omega,
    show 1 ≤ k-j by omega, hjk.le] at hn hj₁ hj₃ hk₁ hk₃ ⊢
  constructor
  · intro h
    apply column_signed hn (by omega) (by omega) hk₁ hj₁ hk₃ hj₃
    linear_combination h
  · exact column_signed hn (by omega) (by omega) hj₁ hk₁ hj₃ hk₃

end Erdos699I3
