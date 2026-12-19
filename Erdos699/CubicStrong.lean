module

public import Erdos699.CubicFilter
public import Erdos699.CubicThreeQ
public import Erdos699.CubicOddSharp

/-!
# A factor of three in the small norm

The determinant occurring in the descent is divisible by three if X is
a unit at three. If three divides the reduced row, one can instead divide
the lattice norm by nine and the determinant by nine simultaneously.
-/
@[expose] public section
namespace Erdos699I3
namespace Lattice

def StrongWitness (e : ℕ) : Prop :=
  ∃ k p d : ℕ, 0 < k ∧ k^2 ≤ 4*e ∧ 0 < p ∧ 0 < d ∧ k^3 = p^2+27*e*d^2 ∧
    (e%4 = 1 → k%4 ≠ 2) ∧ (e%8 = 5 → k%8 ≠ 4)

private theorem lift_norm {k p b : ℤ} {e : ℕ}
    (hk : 0 < k) (hb : k^2 ≤ 4*(e:ℤ)) (hp : p ≠ 0) (hd : b ≠ 0)
    (hq : k^3 = p^2+27*(e:ℤ)*b^2)
    (h4 : (e:ℤ)%4 = 1 → k%4 ≠ 2) (h8 : (e:ℤ)%8 = 5 → k%8 ≠ 4) :
    StrongWitness e := by
  refine ⟨k.toNat,p.natAbs,b.natAbs,by omega,?_,Int.natAbs_pos.mpr hp,Int.natAbs_pos.mpr hd,?_,?_,?_⟩
  · zify
    rw [Int.toNat_of_nonneg hk.le]
    exact hb
  · zify
    rw [Int.toNat_of_nonneg hk.le,sq_abs,sq_abs]
    exact hq
  · omega
  · omega

theorem strong {n j C e w : ℕ} (m : Form.Model n j) (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (heven : 2 ∣ m.N) (d : Cover.Data m.G m.N m.X C m.q)
    (hc : C = e*w^2) (hw : m.X.Coprime w) (hx : ¬3 ∣ m.X) : StrongWitness e := by
  obtain ⟨D,Y,u,v,k,p,b,-,hY,hk,hb,-,hp,hd,hq,ht,-,h4,h8⟩ :=
    evidence m hj hjn hg heven d hc hw
  have h3 := Form.three_dvd_q m hj hjn hg
  obtain ⟨y,hy⟩ : 3 ∣ (Y:ℤ) := by omega
  have hco : IsCoprime 3 (m.X:ℤ) := by
    simpa [Int.isCoprime_iff_nat_coprime] using Nat.prime_three.coprime_iff_not_dvd.mpr hx
  have hb3 : 3 ∣ b := by
    apply (hco.pow_right (n := 3)).dvd_of_dvd_mul_left
    rw [← ht,hy]
    exact ⟨y*(u*(e*u^2-9*v^2))-w*(D:ℤ)*(e*u^2*v-v^3), by ring⟩
  obtain ⟨b',hb'⟩ := hb3
  rw [hb'] at hq hd
  exact lift_norm (b := b') hk hb hp (by omega) (by nlinarith only [hq]) h4 h8

private theorem scaled_norm {X Y D e : ℕ} {u v k p b w : ℤ}
    (hx : 3 ∣ X) (hx9 : ¬9 ∣ X) (hy : 3 ∣ Y) (hD : 3 ∣ D)
    (hv : 3 ∣ v) (hk : 0 < k) (hb : k^2 ≤ 4*(81*(e:ℤ)))
    (hn : 81*(e:ℤ)*u^2+3*v^2 = k*X) (hp : p ≠ 0) (hd : b ≠ 0)
    (hq : k^3 = p^2+3*(81*(e:ℤ))*b^2)
    (ht : (Y:ℤ)*(u*(81*(e:ℤ)*u^2-9*v^2))-w*(D:ℤ)*(3*(81*(e:ℤ))*u^2*v-3*v^3) = (X:ℤ)^3*b)
    (h4 : (81*(e:ℤ))%4 = 1 → k%4 ≠ 2) (h8 : (81*(e:ℤ))%8 = 5 → k%8 ≠ 4) :
    StrongWitness e := by
  obtain ⟨x,hx⟩ := hx
  have hco : IsCoprime 3 (x:ℤ) := by
    simpa [Int.isCoprime_iff_nat_coprime] using
      Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ x by omega)
  obtain ⟨y,hy⟩ := hy
  obtain ⟨a,ha⟩ := hD
  obtain ⟨t,ht'⟩ := hv
  rw [ht',hx] at hn
  rw [ht',hx,ha,hy] at ht
  push_cast at hn ht
  have hk9 : 9 ∣ k := by
    apply (show IsCoprime 9 (x:ℤ) from hco.pow_left (m := 2)).dvd_of_dvd_mul_right
    refine ⟨3*(e:ℤ)*u^2+t^2,?_⟩
    nlinarith only [hn]
  have hb9 : 9 ∣ b := by
    apply (show IsCoprime 9 ((x:ℤ)^3) from (hco.pow_left (m := 2)).pow_right (n := 3)).dvd_of_dvd_mul_left
    refine ⟨y*(u*((e:ℤ)*u^2-t^2))-w*a*(9*(e:ℤ)*u^2*t-t^3),?_⟩
    nlinarith only [ht]
  obtain ⟨r,hr⟩ := hk9
  obtain ⟨s,hs⟩ := hb9
  rw [hr,hs] at hq
  rw [hr] at hk hb h4 h8
  rw [hs] at hd
  have hp27 : 27 ∣ p := by
    apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    exact ⟨r^3-27*(e:ℤ)*s^2,by nlinarith only [hq]⟩
  obtain ⟨z,hz⟩ := hp27
  rw [hz] at hq hp
  exact lift_norm (k := r) (p := z) (b := s) (by omega) (by nlinarith only [hb])
    (by omega) (by omega) (by nlinarith only [hq]) (by omega) (by omega)

theorem strong_scaled {n j C e w : ℕ} (m : Form.Model n j) (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (heven : 2 ∣ m.N) (d : Cover.Data m.G m.N m.X C m.q)
    (hc : C = 81*e*w^2) (hw : m.X.Coprime w) (h3 : 3 ∣ m.N) : StrongWitness e := by
  have hx := (d.three h3).2
  have hJ : ¬ 3 ∣ m.J := by
    intro h
    have hd : m.G * 3 ∣ m.G := by
      rw [m.gcd]
      apply Nat.dvd_gcd
      · rw [← m.gcd]; exact (Nat.mul_dvd_mul_left m.G h3).trans (dvd_of_eq m.row.symm)
      · rw [← m.gcd]; exact (Nat.mul_dvd_mul_left m.G h).trans (dvd_of_eq m.col.symm)
    have := Nat.le_of_dvd d.gpos hd
    have := d.gpos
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
  obtain ⟨D,Y,u,v,k,p,b,hD,hY,hk,hb,hn,hp,hd,hq,ht,hv,h4,h8⟩ :=
    evidence m hj hjn hg heven d hc hw
  have hy := Form.three_dvd_q m hj hjn hg
  have hv' : 3 ∣ v := by
    have hy' : 3 ∣ (m.G:ℤ)*Y := dvd_mul_of_dvd_right (by omega) _
    exact hv (by omega) (by omega)
  push_cast at hb hn hq ht h4 h8
  exact scaled_norm hx hx9 (by omega : 3 ∣ Y) (by omega : 3 ∣ D) hv' hk hb hn hp hd hq ht h4 h8

end Lattice

theorem Cover.Data.factor27 {G N X C q : ℕ} (d : Cover.Data G N X C q)
    (hq : 3 ∣ q) (hx : 3 ∣ X) : 27 ∣ C := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hq
  have he := d.eqn
  rw [hx,hy] at he
  by_cases hN : 3 ∣ N
  · have hm := d.mono
    rw [hx,hy] at hm
    have h1 : 3 ∣ N*G := dvd_mul_of_dvd_left hN _
    have h2 : 27 ∣ C * (4*(N*G)-4) := by
      have h := Nat.mul_pos d.npos d.gpos
      rw [Nat.mul_sub]
      exact ⟨4*x^2-y^2*G^2,by
        have ht := Nat.mul_le_mul_left C (show 4 ≤ 4*(N*G) by omega)
        have hq' : 27*(y^2*G^2)+C*(4*(N*G)) = C*4+27*(4*x^2) := by nlinarith only [hm]
        rw [Nat.mul_sub]
        omega⟩
    exact ((Nat.prime_three.coprime_iff_not_dvd.mpr
      (show ¬ 3 ∣ 4*(N*G)-4 by have := Nat.mul_pos d.npos d.gpos; omega)).pow_left 3).dvd_of_dvd_mul_right h2
  · apply ((Nat.prime_three.coprime_iff_not_dvd.mpr hN).pow_left 3 |>.pow_right 2).dvd_of_dvd_mul_right
    have h : C*N^2+27*y^2 = 27*(4*x^3) := by nlinarith only [he]
    omega

end Erdos699I3
