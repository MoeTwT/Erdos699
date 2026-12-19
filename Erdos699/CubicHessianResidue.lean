module

public import Erdos699.CubicHessianSupport

/-! # Restrictions on the two smallest original discriminants -/

@[expose] public section
namespace Erdos699I3.Hessian

private theorem nine {X q e a : ℕ} (h : 4*X^3=e*(2^a)^2+3*q^2) (hq : 3 ∣ q)
    (he : e=229 ∨ e=469) : (e=229 ∧ a%3=0) ∨ (e=469 ∧ a%3=1) := by
  have hc : X^3%9=0 ∨ X^3%9=1 ∨ X^3%9=8 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt X (by decide : 0 < 9)
    interval_cases X%9 <;> decide
  have hq0 : 9 ∣ q^2 := pow_dvd_pow_of_dvd hq 2
  have hp : (2^a)^2%9=4^(a%3)%9 := by
    rw [← pow_mul,mul_comm a 2,pow_mul]
    have h0 : (4:ℕ)^(3*(a/3))%9=1 := by
      rw [pow_mul,Nat.pow_mod]
      norm_num
    change (4:ℕ)^a%9=_
    conv_lhs => rw [← Nat.mod_add_div a 3,pow_add,Nat.mul_mod,h0,mul_one,Nat.mod_mod]
  have ht := Nat.mod_lt a (by decide : 0 < 3)
  rcases he with rfl|rfl <;> interval_cases a%3 <;> norm_num at hp ⊢ <;> omega

end Erdos699I3.Hessian

namespace Erdos699I3

theorem i3_hessian_small_residue {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ a d e X : ℕ, (d=1 ∨ d=3) ∧ n=n.gcd j*d*2^a ∧ 36 ≤ a ∧ 229 ≤ e ∧
      3*j*(n-j)=(n-1)*(n.gcd j)^2*X ∧
      4*(n.gcd j)^2*X^3=d^4*e*(n-2)^2+12*X^2 ∧
      (e < 568 → 4 ∣ n.gcd j ∧ (e=229 ∨ e=469) ∧
        (d=1 → (e=229 ∧ a%3=0) ∨ (e=469 ∧ a%3=1))) := by
  obtain ⟨m,C,_,D⟩ := Form.exists_data hj hjn hg
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,_,hl,_⟩ := Hessian.associate m hj hjn hg D
  have h8 : (8:ℤ) ∣ f.d := by
    rw [hf]
    exact dvd_neg.mpr (pow_dvd_pow 2 (show 3 ≤ a by omega))
  have hN8 : 8 ∣ m.N := by
    rw [hN]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (show 3 ≤ a by omega)) _
  have hmm := D.mod_eight hN8 m.oddX
  have hr : e%8=0 ∨ e%8=1 ∨ e%8=5 := by
    have hs : m.G^2%8 = 0 ∨ m.G^2%8 = 1 ∨ m.G^2%8 = 4 := by
      have h : m.G^2%8 = (m.G%8)^2%8 := by rw [sq,Nat.mul_mod,sq]
      rw [h]
      have hh := Nat.mod_lt m.G (by decide : 0 < 8)
      interval_cases m.G%8 <;> decide
    rcases hd with rfl|rfl <;> norm_num at he <;> omega
  have hn := m.row
  have hn' : (n : ℤ) = (m.G:ℤ)*m.N := by exact_mod_cast m.row
  have hj' : (j : ℤ) = (m.G:ℤ)*m.J := by exact_mod_cast m.col
  rw [← m.gcd]
  refine ⟨a,d,e,m.X,hd,hn.trans (by rw [hN,mul_assoc]),ha,hl,?_,?_,?_⟩
  · zify [show j ≤ n by omega,show 1 ≤ n by omega]
    rw [hn',hj']
    linear_combination (m.G:ℤ)^2*m.left
  · rw [he]
    have hh := D.eqn
    have hm := D.mono
    zify [show 2 ≤ n by omega] at hh hm ⊢
    rw [hn']
    linear_combination (m.G:ℤ)^2*hh+hm
  · intro hsmall
    have h' := f.below_568 ⟨ho,h8,hc⟩ (by omega) (by omega) hnd hsmall
    have hoe : e=229 ∨ e=469 := by omega
    have he' : C%8=e%8 := by rcases hd with rfl|rfl <;> norm_num at he <;> omega
    have hmg : 4 ∣ m.G := by
      have hrG : m.G%8=0 ∨ m.G%8=4 := by
        rw [Nat.mul_mod,Nat.pow_mod] at hmm
        have := Nat.mod_lt m.G (by decide : 0 < 8)
        interval_cases m.G%8 <;> norm_num at hmm ⊢ <;> omega
      omega
    refine ⟨hmg,hoe,?_⟩
    intro hd1
    subst d
    simp only [one_mul,one_pow] at he hN
    apply Hessian.nine (X:=m.X) _ (Form.three_dvd_q m hj hjn hg) hoe
    rw [he,← hN]
    exact D.eqn

end Erdos699I3
