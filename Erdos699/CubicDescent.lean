module

public import Erdos699.CubicLattice
public import Erdos699.CubicForm
public import Erdos699.CubicExclusion

/-!
# A smaller norm equation with a nonzero second component

An irreducible cubic forces every nonzero vector in a rank-two lattice
to have nonzero cubic value. Its shortest vector gives k² ≤ 4e and
k³ = p² + 3e d², with d nonzero. The parameter e can be C or the
quotient of C by any square with root coprime to X.
-/

@[expose] public section
namespace Erdos699I3.Lattice

private def F (X Y r u : ℤ) := 3*r^3-3*X*r*u^2+2*Y*u^3

private theorem transform {e X D Y u v r : ℤ} (hn : X^3 = e*D^2+3*Y^2)
    (hr : X*r = Y*u-D*v) :
    D^2*(Y*(u*(e*u^2-9*v^2))-D*(3*e*u^2*v-3*v^3)) = -(X^3*F X Y r u) := by
  have h : X^3*F X Y r u =
      3*(X*r)^3-3*X^3*(X*r)*u^2+2*X^3*Y*u^3 := by unfold F; ring
  rw [h,hr,hn]
  ring

private theorem nonzero {e X D Y : ℤ} (hx : 0 < X) (hD : 0 < D)
    (hn : X^3 = e*D^2+3*Y^2) (hirr : ∀ r u, u ≠ 0 → F X Y r u ≠ 0)
    (u v : ℤ) (hu : u ≠ 0 ∨ v ≠ 0) :
    Y*(u*(e*u^2-9*v^2))-D*(3*e*u^2*v-3*v^3) ≠ 0 := by
  intro h
  by_cases hu0 : u = 0
  · have hv := hu.resolve_left (not_not.mpr hu0)
    apply (mul_ne_zero (mul_ne_zero hD.ne' (show (3:ℤ) ≠ 0 by decide)) (pow_ne_zero 3 hv))
    rw [hu0] at h
    linear_combination h
  apply hirr (Y*u-D*v) (X*u) (mul_ne_zero hx.ne' hu0)
  unfold F
  rw [show 3*(Y*u-D*v)^3-3*X*(Y*u-D*v)*(X*u)^2+2*Y*(X*u)^3 =
      3*(Y*u-D*v)^3-3*X^3*(Y*u-D*v)*u^2+2*Y*X^3*u^3 by ring,hn]
  linear_combination -D^2*h

private theorem norm {e X D Y u v k : ℤ} (hx : 0 < X) (hn : X^3 = e*D^2+3*Y^2)
    (hk : e*u^2+3*v^2 = k*X)
    (hd : X^3 ∣ Y*(u*(e*u^2-9*v^2))-D*(3*e*u^2*v-3*v^3))
    (hne : Y*(u*(e*u^2-9*v^2))-D*(3*e*u^2*v-3*v^3) ≠ 0)
    (hpn : e*D*(u*(e*u^2-9*v^2))+3*Y*(3*e*u^2*v-3*v^3) ≠ 0) :
    ∃ p d : ℤ, p ≠ 0 ∧ d ≠ 0 ∧ k^3 = p^2+3*e*d^2 ∧
      Y*(u*(e*u^2-9*v^2))-D*(3*e*u^2*v-3*v^3) = X^3*d := by
  let U := u*(e*u^2-9*v^2)
  let V := 3*e*u^2*v-3*v^3
  have h : (e*D*U+3*Y*V)^2+3*e*(Y*U-D*V)^2 = (X^3)^2*k^3 := by
    calc
      _ = (e*D^2+3*Y^2)*(e*U^2+3*V^2) := by ring
      _ = X^3*(e*u^2+3*v^2)^3 := by rw [← hn]; unfold U V; ring
      _ = _ := by rw [hk]; ring
  obtain ⟨d,hd⟩ := hd
  change Y*U-D*V = X^3*d at hd
  change Y*U-D*V ≠ 0 at hne
  rw [hd] at h hne
  have hp : X^3 ∣ e*D*U+3*Y*V := by
    apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    exact ⟨k^3-3*e*d^2,by linear_combination h⟩
  obtain ⟨p,hp⟩ := hp
  change e*D*U+3*Y*V ≠ 0 at hpn
  rw [hp] at hpn
  refine ⟨p,d,right_ne_zero_of_mul hpn,right_ne_zero_of_mul hne,?_,hd⟩
  rw [hp] at h
  apply mul_left_cancel₀ (show (X^3)^2 ≠ 0 by positivity)
  linear_combination -h

private theorem transfer {e X D Y J w z : ℤ} (hx : 0 < X) (hD : 0 < D)
    (he : 0 < e) (ho : ¬ 2 ∣ X) (hw0 : 0 < w) (hw : IsCoprime X w)
    (hn : X^3 = e*(w*D)^2+3*Y^2) (hz : Y = X*J+D*z) (hc : X ∣ e*w^2+3*z^2)
    (hf : ∀ u t, D^2 ∣ 2*F X Y (J*u-D*t) u)
    (hirr : ∀ r u, u ≠ 0 → F X Y r u ≠ 0) :
    ∃ u v k p d : ℤ, (¬2 ∣ u ∨ ¬2 ∣ v) ∧ 0 < k ∧ k^2 ≤ 4*e ∧
      e*u^2+3*v^2 = k*X ∧ p ≠ 0 ∧ d ≠ 0 ∧ k^3 = p^2+3*e*d^2 ∧
      Y*(u*(e*u^2-9*v^2))-w*D*(3*e*u^2*v-3*v^3) = X^3*d ∧
      (3 ∣ X → 3 ∣ z → 3 ∣ v) := by
  obtain ⟨a,b,hab⟩ := hw
  let s := z*b
  let l := -a*z
  have hsl : w*s = z+X*l := by unfold s l; linear_combination z*hab
  have hcs : X ∣ e+3*s^2 := by
    have hw' : IsCoprime X w := ⟨a,b,hab⟩
    apply (hw'.pow_right (n := 2)).dvd_of_dvd_mul_left
    rw [show w^2*(e+3*s^2) = e*w^2+3*(w*s)^2 by ring, hsl,
      show e*w^2+3*(z+X*l)^2 = (e*w^2+3*z^2) + X*(6*z*l+3*X*l^2) by ring]
    exact dvd_add hc (dvd_mul_right _ _)
  obtain ⟨u,v,t,k,hv,hpar,hk,hk',heq⟩ := min_vector he hx ho hcs
  let r := J*u-D*(l*u+w*t)
  have hr : X*r = Y*u-w*D*v := by
    unfold r
    rw [hz,hv]
    linear_combination D*u*hsl
  let L := Y*(u*(e*u^2-9*v^2))-w*D*(3*e*u^2*v-3*v^3)
  have hL : (w*D)^2*L = -(X^3*F X Y r u) := transform hn hr
  have hv' : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    rw [h.1,h.2] at heq
    nlinarith only [mul_pos hk hx,heq]
  have hne : L ≠ 0 := nonzero hx (mul_pos hw0 hD) hn hirr u v hv'
  have hpn : e*(w*D)*(u*(e*u^2-9*v^2))+3*Y*(3*e*u^2*v-3*v^3) ≠ 0 := by
    intro h
    have huv : -3*v ≠ 0 ∨ e*u ≠ 0 := by
      rcases hv' with h|h
      · exact Or.inr (mul_ne_zero he.ne' h)
      · exact Or.inl (mul_ne_zero (by decide) h)
    apply nonzero hx (mul_pos hw0 hD) hn hirr (-3*v) (e*u) huv
    linear_combination 3*e*h
  have hd : X^3 ∣ L := by
    have h2 : IsCoprime X 2 := by
      rw [Int.isCoprime_iff_nat_coprime]
      apply Nat.coprime_two_right.mpr
      exact Nat.odd_iff.mpr (by omega)
    have hw' : IsCoprime X w := ⟨a,b,hab⟩
    apply ((h2.mul_right (hw'.pow_right (n := 2))).pow_left (m := 3)).dvd_of_dvd_mul_left
    obtain ⟨b',hb⟩ := hf u (l*u+w*t)
    change 2*F X Y r u = D^2*b' at hb
    refine ⟨-b',?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hD.ne')
    linear_combination 2*hL - X^3*hb
  obtain ⟨p,d,hp,hd',hh,hdv⟩ := norm hx hn heq hd hne hpn
  refine ⟨u,v,k,p,d,hpar,hk,hk',heq,hp,hd',hh,hdv,?_⟩
  intro h3 hz3
  rw [hv]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hz3 b) u) (dvd_mul_of_dvd_left h3 t)

private theorem square_parity (x : ℤ) : 4 ∣ x^2 ∨ x^2%8 = 1 := by
  rcases Int.even_or_odd x with ⟨a,ha⟩|⟨a,ha⟩
  · left
    exact ⟨a^2,by rw [ha]; ring⟩
  · right
    have hd : (2:ℤ) ∣ a*(a+1) := by
      rcases Int.even_or_odd a with h|h
      · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
      · obtain ⟨b,hb⟩ := h
        exact dvd_mul_of_dvd_right (show (2:ℤ) ∣ a+1 by omega) _
    rw [ha,show (2*a+1)^2 = 4*(a*(a+1))+1 by ring]
    omega

private theorem parity {X e u v k : ℤ} (ho : ¬2 ∣ X) (hp : ¬2 ∣ u ∨ ¬2 ∣ v)
    (hk : e*u^2+3*v^2 = k*X) :
    (e%4 = 1 → k%4 ≠ 2) ∧ (e%8 = 5 → k%8 ≠ 4) := by
  have hu := square_parity u
  have hv := square_parity v
  constructor
  · intro h h'
    have he : e*u^2%4 = u^2%4 := by rw [Int.mul_emod,h,one_mul,Int.emod_emod]
    have hh : k*X%4 = 2 := by rw [Int.mul_emod,h']; omega
    omega
  · intro h h'
    have he : e*u^2%8 = 5*(u^2%8)%8 := by rw [Int.mul_emod,h]
    have hh : k*X%8 = 4 := by rw [Int.mul_emod,h']; omega
    have : ¬4 ∣ u^2 ∨ ¬4 ∣ v^2 := by
      exact hp.imp (fun hn hd => hn (Int.prime_two.dvd_of_dvd_pow (by omega : (2:ℤ) ∣ u^2)))
        fun hn hd => hn (Int.prime_two.dvd_of_dvd_pow (by omega : (2:ℤ) ∣ v^2))
    omega

/-- An obstruction involving only the much smaller parameter e. -/
def Witness (e : ℕ) : Prop :=
  ∃ k p d : ℕ, 0 < k ∧ k^2 ≤ 4*e ∧ 0 < p ∧ 0 < d ∧ k^3 = p^2 + 3*e*d^2 ∧
    (e%4 = 1 → k%4 ≠ 2) ∧ (e%8 = 5 → k%8 ≠ 4)

private theorem norm_congruence {X C D G Y : ℤ}
    (he : X^3 = C*D^2+3*Y^2)
    (hm : 3*Y^2*G^2+2*C*D*G = C+3*X^2) :
    X ∣ C+3*(G*Y-X)^2 := by
  have h : X ∣ C*(G*D-1) := by
    apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    refine ⟨C*(G^2*X-3),?_⟩
    linear_combination -C*G^2*he - C*hm
  rw [show C+3*(G*Y-X)^2 = X*(6*X-6*G*Y)-2*(C*(G*D-1)) by linear_combination hm]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right h _)

theorem evidence {n j C e w : ℕ} (m : Form.Model n j) (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (heven : 2 ∣ m.N) (d : Cover.Data m.G m.N m.X C m.q)
    (hc : C = e*w^2) (hw : m.X.Coprime w) :
    ∃ (D Y : ℕ) (u v k p b : ℤ), m.N = 2*D ∧ m.q = 2*Y ∧
      0 < k ∧ k^2 ≤ 4*(e:ℤ) ∧ (e:ℤ)*u^2+3*v^2 = k*m.X ∧ p ≠ 0 ∧ b ≠ 0 ∧
      k^3 = p^2+3*(e:ℤ)*b^2 ∧
      (Y:ℤ)*(u*(e*u^2-9*v^2))-w*(D:ℤ)*(3*e*u^2*v-3*v^3) = (m.X:ℤ)^3*b ∧
      (3 ∣ (m.X:ℤ) → 3 ∣ (m.G:ℤ)*Y-m.X → 3 ∣ v) ∧
      ((e:ℤ)%4 = 1 → k%4 ≠ 2) ∧ ((e:ℤ)%8 = 5 → k%8 ≠ 4) := by
  obtain ⟨D,hD⟩ := heven
  have h0 := d.eqn
  rw [hD,show C*(2*D)^2 = 4*(C*D^2) by ring] at h0
  obtain ⟨Y,hY⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ m.q^2 by omega)
  have he : (m.X:ℤ)^3 = C*(D:ℤ)^2+3*(Y:ℤ)^2 := by
    rw [hY] at h0
    zify at h0
    nlinarith only [h0]
  have hm : 3*(Y:ℤ)^2*(m.G:ℤ)^2+2*C*D*m.G = C+3*(m.X:ℤ)^2 := by
    have hh := d.mono
    rw [hY,hD] at hh
    zify at hh
    nlinarith only [hh]
  have hz : (Y:ℤ) = m.X*(m.J:ℤ)+D*((m.G:ℤ)*Y-m.X) := by
    have hh := m.right
    rw [hY,hD] at hh
    push_cast at hh
    nlinarith only [hh]
  have hcon := norm_congruence he hm
  have hc' : (C:ℤ) = (e:ℤ)*w^2 := by exact_mod_cast hc
  rw [hc',mul_assoc,← mul_pow] at he
  rw [hc'] at hcon
  have hf : ∀ u t : ℤ, (D:ℤ)^2 ∣ 2*F m.X Y (m.J*u-D*t) u := by
    intro u t
    obtain ⟨b,hb⟩ := Form.lattice m (2*u) t
    unfold Form.Model.form at hb
    rw [hD,hY] at hb
    push_cast at hb
    refine ⟨b,?_⟩
    unfold F
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination hb
  have hirr : ∀ r u, u ≠ 0 → F m.X Y r u ≠ 0 := by
    intro r u hu
    have hh := Form.nonzero m hj hjn hg r u hu
    unfold Form.Model.form at hh
    rw [hY] at hh
    push_cast at hh
    exact hh
  have hw' : IsCoprime (m.X:ℤ) (w:ℤ) := by simpa [Int.isCoprime_iff_nat_coprime]
  have hodd : ¬ 2 ∣ (m.X:ℤ) := by exact_mod_cast m.oddX.not_two_dvd_nat
  have hxp := d.xpos
  have hnp := d.npos
  have hcp := d.cpos
  have hepos : 0 < e := Nat.pos_of_mul_pos_right (hc ▸ hcp : 0 < e*w^2)
  have hwpos : 0 < w := by
    by_contra! h
    have : w = 0 := by omega
    simp [this] at hc
    omega
  obtain ⟨u,v,k,p,b,hpar,hk,hb,hu,hp,hd,hq,hdv,hv3⟩ :=
    transfer (by omega) (by omega) (by omega) hodd (by omega) hw' he hz hcon hf hirr
  exact ⟨D,Y,u,v,k,p,b,hD,hY,hk,hb,hu,hp,hd,hq,hdv,hv3,parity hodd hpar hu⟩

theorem witness {n j C e w : ℕ} (m : Form.Model n j) (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (heven : 2 ∣ m.N) (d : Cover.Data m.G m.N m.X C m.q)
    (hc : C = e*w^2) (hw : m.X.Coprime w) : Witness e := by
  obtain ⟨_,_,_,_,k,p,b,-,-,hk,hb,-,hp,hd,hq,-,-,h4,h8⟩ :=
    evidence m hj hjn hg heven d hc hw
  refine ⟨k.toNat,p.natAbs,b.natAbs,by omega,?_,Int.natAbs_pos.mpr hp,Int.natAbs_pos.mpr hd,?_,?_,?_⟩
  · zify
    rw [Int.toNat_of_nonneg hk.le]
    exact hb
  · zify
    rw [Int.toNat_of_nonneg hk.le,sq_abs,sq_abs]
    exact hq
  · omega
  · omega

end Erdos699I3.Lattice
