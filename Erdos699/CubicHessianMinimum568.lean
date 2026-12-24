module

public import Erdos699.CubicHessianSquare
public import Erdos699.CubicRepresentatives
public import Erdos699.CubicPiFactor
public import Erdos699.CubicUnitsFactor
public import Erdos699.CubicUnitsSieve

/-!
# Excluding the two small Hessian discriminants on every cubic row

The same direction supplies the value of the binary form and of its Hessian.
In either small order its norm is the exact power of two, so that division by
π and reduction of the resulting unit place it in the simultaneous sieve.
The exponent of two is unrestricted above.
-/

@[expose] public section
namespace Erdos699I3
namespace Hessian

namespace Units.Sieve

/-- Putting the exact factor of norm two and the modular unit factorization
together gives the three exponents in the simultaneous sieve. -/
theorem primitive_congruence (s : Bool) {a : ℕ} {x y : ℤ} (ho : Odd x ∨ Odd y)
    (hf : F s x y = -(2^a:ℤ)) :
    ∃ b c : ℕ, Cong (modulus s) (-x,y,0)
      (mul s (mul s (pow s (pi s) a) (pow s (u s) b)) (pow s (v s) c)) := by
  have hn : norm s (-x,y,0) = - F s x y := by cases s <;> simp [norm,F] <;> ring
  rw [hf,neg_neg] at hn
  obtain ⟨w,hw,he⟩ := pi_factor ho hn
  obtain ⟨b,c,hbc⟩ := unit_factor s (modulus s) (by cases s <;> decide) w hw
  refine ⟨b,c,?_⟩
  rw [he,mul_assoc]
  exact (Cong.refl _ _).mul hbc

private theorem forbid (s : Bool) {a : ℕ} {x y z p q : ℤ}
    (ha : 36 ≤ a) (ho : Odd x ∨ Odd y) (hf : F s x y = -(2^a:ℤ))
    (hz : Z s x y = z) (h8 : z%8=1)
    (hp : 4*z^3-27*e s*(2^a:ℤ)^2+12*e s*z=p^2)
    (hq : (64:ℤ) ∣ z*(z^2+3*e s)-q^2) : False := by
  obtain ⟨b,c,hbc⟩ := primitive_congruence s ho hf
  exact Erdos699I3.Hessian.Units.Sieve.exclude s ha hbc hz h8 (p:=p) (by rwa [hf,neg_sq]) hq

end Units.Sieve

namespace Binary

private theorem square_classes {z q : ℤ} {e : ℕ} (h8 : z%8=1)
    (hq : (64:ℤ) ∣ z*(z^2+3*(e:ℤ))-q^2) :
    e%8=0 ∨ e%8=1 ∨ e%8=5 := by
  have hs : q^2%8=0 ∨ q^2%8=1 ∨ q^2%8=4 := by
    rw [sq,Int.mul_emod]
    have := Int.emod_nonneg q (by decide : (8:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos q (by decide : (0:ℤ) < 8)
    interval_cases q%8 <;> decide
  obtain ⟨k,hk⟩ : (8:ℤ) ∣ z-1 := by omega
  have hd : (8:ℤ) ∣ z*(z^2+3*(e:ℤ))-(1+3*(e:ℤ)) := by
    refine ⟨k*(z^2+z+1+3*e),?_⟩
    linear_combination (z^2+z+1+3*(e:ℤ))*hk
  omega

private theorem pick_order {f : Binary} {a e : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ht : f.d=-(2^a:ℤ)) (he : e=229 ∨ e=469) :
    ∃ (s : Bool) (x y : ℤ), Units.Sieve.e s=e ∧ (Odd x ∨ Odd y) ∧
      Units.Sieve.F s x y=-(2^a:ℤ) ∧ Units.Sieve.Z s x y=f.C := by
  rcases he with rfl|rfl
  · obtain ⟨x,y,ho,hf,hz⟩ := rep229 hv (by simpa using hd)
    refine ⟨false,x,y,by decide,ho,?_,hz⟩
    rw [← ht,← hf]
    simp [eval,Units.Sieve.F]
    ring
  · obtain ⟨x,y,ho,hf,hz⟩ := rep469 hv (by simpa using hd)
    refine ⟨true,x,y,by decide,ho,?_,hz⟩
    rw [← ht,← hf]
    simp [eval,Units.Sieve.F]
    ring

/-- The lower bound needs both square tests at the very same direction. -/
theorem minimum_568 (f : Binary) {a e : ℕ} (hv : f.Valid) (he : 0 < e)
    (hd : f.disc=e) (ha : 36 ≤ a) (ht : f.d=-(2^a:ℤ)) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*(e:ℤ))-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*(e:ℤ)*(2^a:ℤ)^2+12*(e:ℤ)*f.C=y^2) :
    568 ≤ e := by
  by_contra! hs
  obtain ⟨q,hq⟩ := hq
  obtain ⟨p,hp⟩ := hp
  have hcls := square_classes h8 hq
  have hsmall := f.below_568 hv he (by omega) hd hs
  obtain ⟨s,x,y,hse,ho,hf,hz⟩ := pick_order hv hd ht (by omega)
  rw [← hse] at hp hq
  exact Units.Sieve.forbid s ha ho hf hz h8 hp hq

end Binary

/-- The discriminant bound for the original cubic, retaining its distinguished
direction and both possible normalizing factors. -/
theorem associate_568 {n j C : ℕ} (m : Form.Model n j)
    (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (D : Cover.Data m.G m.N m.X C m.q) :
    ∃ (a d e : ℕ) (f : Binary), (d=1 ∨ d=3) ∧ m.N=d*2^a ∧ 36 ≤ a ∧
      d^4*e=C ∧ f.disc=e ∧ f.Nonzero ∧ Odd f.c ∧ f.d = -(2^a:ℤ) ∧
      Witness e ∧ 568 ≤ e ∧ (d:ℤ)^2*f.C=3*m.X := by
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,hw,hl,-,hz⟩ :=
    associate_with_C m hj hjn hg D
  have h8 : (8:ℤ) ∣ f.d := by
    rw [hf]
    exact dvd_neg.mpr (pow_dvd_pow 2 (show 3 ≤ a by omega))
  obtain ⟨hC,hq,hp⟩ := f.square_conditions D hd hN ha he ho hf hz
  have hbound := f.minimum_568 ⟨ho,h8,hc⟩ (by omega : 0 < e) hnd ha hf hC hq hp
  exact ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,hw,hbound,hz⟩

end Hessian

/-- Uniform discriminant and gcd bounds, with no parity condition on the gcd. -/
theorem i3_hessian_profile_568 {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ (a d e : ℕ) (f : Hessian.Binary),
      (d=1 ∨ d=3) ∧ n=n.gcd j*d*2^a ∧ 36 ≤ a ∧ f.disc=e ∧ f.Nonzero ∧ Odd f.c ∧
      f.d = -(2^a:ℤ) ∧ Hessian.Witness e ∧ 568 ≤ e ∧
      16*e*(n.gcd j*d)^4 < 27*n ∧ 9088*(n.gcd j)^4 < 27*n ∧
      ∀ u : ℕ, u ∣ n → Odd u → 9088*u^4 < 27*n := by
  obtain ⟨m,C,_,D⟩ := Form.exists_data hj hjn hg
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,hw,hl,-⟩ := Hessian.associate_568 m hj hjn hg D
  have hn := m.row
  have hJ : m.J ≤ m.N := by
    apply Nat.le_of_mul_le_mul_left _ D.gpos
    rw [← hn,← m.col]
    omega
  have hX : 3*(m.J*(m.N-m.J)) = (n-1)*m.X := by
    have hh := m.left
    rw [show (m.G:ℤ)*m.N = n by exact_mod_cast hn.symm] at hh
    zify [hJ,show 1 ≤ n by omega]
    linarith only [hh]
  have hz := Cover.sharp D m.even hn (by omega) (Nat.add_sub_of_le hJ).symm hX
  have hsz : 16*e*(m.G*d)^4 < 27*n := by rw [← he] at hz; linarith only [hz]
  have hrow : n=m.G*d*2^a := hn.trans (by rw [hN,mul_assoc])
  have hgd : m.G ≤ m.G*d := Nat.le_mul_of_pos_right _ (by omega)
  have hgb : 9088*m.G^4 < 27*n := by
    linarith only [hsz,Nat.mul_le_mul hl (Nat.pow_le_pow_left hgd 4)]
  rw [← m.gcd]
  exact ⟨a,d,e,f,hd,hrow,ha,hnd,hc,ho,hf,hw,hl,hsz,hgb,
    fun _ hu hodd => i3_hessian_odd hj hjn hg hu hodd⟩

theorem i3_hessian_gcd {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    9088*(n.gcd j)^4 < 27*n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := i3_hessian_profile_568 hj hjn hg
  exact h

end Erdos699I3
