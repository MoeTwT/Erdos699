module

public import Erdos699.CubicStrong

/-!
# A complementary primitive lattice when X is a multiple of three

After dividing the original norm by 27, the new equation is
x³ = e A² + y². If the rational cubic is irreducible, its lattice
yields a non-trivial representation k³ = p² + e b² with 3 k² ≤ 4e.
-/
@[expose] public section
namespace Erdos699I3.Lattice.Twist

private def F (x y r u : ℤ) := r^3-3*x*r*u^2+2*y*u^3
private def U (e u v : ℤ) := u*(e*u^2-3*v^2)
private def V (e u v : ℤ) := v*(3*e*u^2-v^2)

private theorem transform {x e A y u v : ℤ} (hn : x^3 = e*A^2+y^2) :
    A^2*(y*U e u v-A*V e u v) = -F x y (y*u-A*v) (x*u) := by
  unfold F U V
  linear_combination u^2*(3*A*v-y*u)*hn

private theorem nonzero {x e A y : ℤ} (hx : 0 < x) (ha : 0 < A)
    (hn : x^3 = e*A^2+y^2)
    (hirr : ∀ r u, u ≠ 0 → F x y r u ≠ 0)
    (u v : ℤ) (huv : u ≠ 0 ∨ v ≠ 0) : y*U e u v-A*V e u v ≠ 0 := by
  intro hh
  have h := transform (u := u) (v := v) hn
  rw [hh,mul_zero] at h
  by_cases hu : u = 0
  · have hv := huv.resolve_left (not_not.mpr hu)
    rw [hu] at h
    simp [F,ha.ne',hv] at h
  · exact hirr (y*u-A*v) _ (mul_ne_zero hx.ne' hu) (by omega)

private theorem primitive {x e A y : ℤ} (hx : 0 < x) (he : 0 < e) (ha : 0 < A)
    (ho : ¬ 2 ∣ x) (hcop : IsCoprime x A) (hn : x^3 = e*A^2+y^2)
    (hirr : ∀ r u, u ≠ 0 → F x y r u ≠ 0) :
    ∃ k p b : ℤ, 0 < k ∧ 3*k^2 ≤ 4*e ∧ p ≠ 0 ∧ b ≠ 0 ∧ k^3 = p^2+e*b^2 := by
  obtain ⟨a,c,hac⟩ := hcop
  have hc : IsCoprime x A := ⟨a,c,hac⟩
  let z := c*y
  have hz : x ∣ y-A*z := ⟨a*y,by unfold z; linear_combination -y*hac⟩
  obtain ⟨l,hl⟩ := hz
  have hd : x ∣ e+z^2 := by
    apply (hc.pow_right (n := 2)).dvd_of_dvd_mul_left
    refine ⟨x^2-l*(y+A*z),?_⟩
    linear_combination -hn - (y+A*z)*hl
  obtain ⟨u,v,t,K,hv,-,hK,hb,hq⟩ :=
    min_vector (show 0 < 3*e by omega) hx ho
      (show x ∣ 3*e+3*z^2 by rw [← mul_add]; exact dvd_mul_of_dvd_right hd _)
  have hq' : x ∣ e*u^2+v^2 := by
    obtain ⟨r,hr⟩ := hd
    refine ⟨r*u^2+2*z*u*t+x*t^2,?_⟩
    rw [hv]
    linear_combination u^2*hr
  obtain ⟨k,hk⟩ := hq'
  have hK' : K = 3*k := by
    apply mul_right_cancel₀ hx.ne'
    linear_combination 3*hk - hq
  rw [hK'] at hK hb
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    rw [h.1,h.2] at hk
    have hkp : 0 < k := by omega
    nlinarith only [hk,mul_pos hx hkp]
  have hr : y*u-A*v = x*(l*u-A*t) := by
    rw [hv]
    linear_combination u*hl
  have hL : x^3 ∣ y*U e u v-A*V e u v := by
    apply ((hc.pow_left (m := 3)).pow_right (n := 2)).dvd_of_dvd_mul_left
    rw [transform hn,hr]
    exact ⟨-F x y (l*u-A*t) u,by unfold F; ring⟩
  have hne := nonzero hx ha hn hirr u v huv
  have hpn : e*A*U e u v+y*V e u v ≠ 0 := by
    intro h
    have huv' : -v ≠ 0 ∨ e*u ≠ 0 := by
      rcases huv with h'|h'
      · exact Or.inr (mul_ne_zero he.ne' h')
      · exact Or.inl (neg_ne_zero.mpr h')
    apply nonzero hx ha hn hirr (-v) (e*u) huv'
    unfold U V at h ⊢
    linear_combination e*h
  obtain ⟨b,hb'⟩ := hL
  have hi : (e*A*U e u v+y*V e u v)^2 + e*(x^3*b)^2 = (x^3)^2*k^3 := by
    rw [← hb',show (x^3)^2*k^3 = x^3*(x*k)^3 by ring,← hk,hn]
    unfold U V
    ring
  have hp : x^3 ∣ e*A*U e u v+y*V e u v := by
    apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    exact ⟨k^3-e*b^2,by linear_combination hi⟩
  obtain ⟨p,hp⟩ := hp
  rw [hp] at hpn hi
  rw [hb'] at hne
  refine ⟨k,p,b,by omega,by nlinarith only [hb],right_ne_zero_of_mul hpn,right_ne_zero_of_mul hne,?_⟩
  apply mul_left_cancel₀ (show (x^3)^2 ≠ 0 by positivity)
  linear_combination -hi


def Witness (e : ℕ) : Prop :=
  ∃ k p b : ℕ, 0 < k ∧ 3*k^2 ≤ 4*e ∧ 0 < p ∧ 0 < b ∧ k^3 = p^2+e*b^2

private theorem coprime {n j x : ℕ} (m : Form.Model n j) (hp : 0 < m.G)
    (hx : m.X = 3*x) : x.Coprime m.N := by
  have ho : Odd x := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp m.oddX; omega)
  have ht := (Nat.coprime_two_right.mpr ho).pow_right (n.factorization 2)
  by_cases h3 : 3 ∣ m.N
  swap
  · have hd := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.dvd_of_dvd_mul_left m.support
    exact ht.of_dvd_right hd
  have hJ : ¬ 3 ∣ m.J := by
    intro h
    have hd : m.G * 3 ∣ m.G := by
      rw [m.gcd]
      apply Nat.dvd_gcd
      · rw [← m.gcd]; exact (Nat.mul_dvd_mul_left m.G h3).trans (dvd_of_eq m.row.symm)
      · rw [← m.gcd]; exact (Nat.mul_dvd_mul_left m.G h).trans (dvd_of_eq m.col.symm)
    have := Nat.le_of_dvd hp hd
    omega
  have hx9 : ¬ 9 ∣ m.X := by
    intro h
    obtain ⟨x,hx'⟩ := h
    have hl := m.left
    rw [hx'] at hl
    push_cast at hl
    have hd : (3:ℤ) ∣ (m.J:ℤ)*(m.N-(m.J:ℤ)) :=
      ⟨((m.G:ℤ)*m.N-1)*x,by nlinarith only [hl]⟩
    rcases Int.prime_three.dvd_mul.mp hd with h|h <;> omega

  have h3x := (Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬ 3 ∣ x by omega)).symm
  exact (h3x.mul_right ht).of_dvd_right m.support

theorem witness {n j C e w : ℕ} (m : Form.Model n j) (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (heven : 2 ∣ m.N) (d : Cover.Data m.G m.N m.X C m.q)
    (hc : C = 27*e*w^2) (hw : m.X.Coprime w) : Witness e := by
  obtain ⟨D,hD⟩ := heven
  have hq := Form.three_dvd_q m hj hjn hg
  have hn := d.eqn
  rw [hD,hc,show 27*e*w^2*(2*D)^2=108*(e*(w*D)^2) by ring] at hn
  have h2 := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ m.q^2 by omega)
  obtain ⟨y,hy⟩ : 6 ∣ m.q := by omega
  obtain ⟨x,hx⟩ := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ m.X^3 by omega)
  rw [hy,hx] at hn
  have hn' : x^3 = e*(w*D)^2+y^2 := by nlinarith only [hn]
  have hxo : Odd x := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp m.oddX; omega)
  have hxp : 0 < x := by have := d.xpos; omega
  have hcp : 0 < 27*e*w^2 := hc ▸ d.cpos
  have hep : 0 < e := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hcp)
  have hwp : 0 < w := Nat.pos_of_mul_pos_right (by
    rw [sq] at hcp
    exact Nat.pos_of_mul_pos_left hcp : 0 < w*w)
  have hA : 0 < w*D := Nat.mul_pos hwp (by have := d.npos; omega)
  have hXw := hw.of_dvd_left (show x ∣ m.X from ⟨3,by omega⟩)
  have hXD := (coprime m d.gpos hx).of_dvd_right (show D ∣ m.N from ⟨2,by omega⟩)
  have hirr : ∀ r u, u ≠ 0 → F x y r u ≠ 0 := by
    intro r u hu hf
    apply Form.nonzero m hj hjn hg r u hu
    unfold Form.Model.form
    rw [hx,hy]
    push_cast
    unfold F at hf
    linear_combination 3*hf
  obtain ⟨k,p,b,hk,hb,hp,hd,he⟩ := primitive (x := x) (e := e) (y := y) (A := (↑(w*D) : ℤ))
    (by omega) (by omega) (by omega) (by exact_mod_cast hxo.not_two_dvd_nat)
    (by rw [Int.isCoprime_iff_nat_coprime]; exact hXw.mul_right hXD)
    (by exact_mod_cast hn') hirr
  refine ⟨k.toNat,p.natAbs,b.natAbs,by omega,?_,Int.natAbs_pos.mpr hp,Int.natAbs_pos.mpr hd,?_⟩
  · zify
    rw [Int.toNat_of_nonneg hk.le]
    exact hb
  · zify
    rw [Int.toNat_of_nonneg hk.le,sq_abs,sq_abs]
    exact he

theorem Witness.large {e : ℕ} (h : Witness e) : 3 ≤ e := by
  obtain ⟨k,p,b,hk,hb,hp,hd,he⟩ := h
  by_contra! ht
  have hk1 : k = 1 := by nlinarith only [hk,hb,ht]
  have he1 : 0 < e := by nlinarith only [hk,hb]
  have h1 := Nat.mul_pos he1 (pow_pos hd 2)
  rw [hk1] at he
  have h2 := pow_pos hp 2
  omega

theorem not_dyadic {n j C : ℕ} (m : Form.Model n j) (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (heven : 2 ∣ m.N) (d : Cover.Data m.G m.N m.X C m.q)
    (a : ℕ) : C ≠ 27*2^a := by
  intro h
  rcases Nat.even_or_odd a with ⟨t,ht⟩|⟨t,ht⟩
  · have hh := witness (e := 1) m hj hjn hg heven d
      (by rw [h,ht,pow_add,mul_one,sq]) ((Nat.coprime_two_right.mpr m.oddX).pow_right t)
    exact (by decide : ¬ 3 ≤ 1) hh.large
  · have hh := witness (e := 2) m hj hjn hg heven d
      (by rw [h,ht,pow_succ,mul_comm 2 t,pow_mul]; ring)
      ((Nat.coprime_two_right.mpr m.oddX).pow_right t)
    exact (by decide : ¬ 3 ≤ 2) hh.large

end Erdos699I3.Lattice.Twist
