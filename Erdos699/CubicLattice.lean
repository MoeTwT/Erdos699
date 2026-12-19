module

public import Erdos699.CubicNorm

/-!
# A reduced binary quadratic form attached to the cubic norm

The lattice of (u,v) with X dividing Bu - Av has determinant X since
gcd(A,X)=1. A shortest vector for e*u²+3*v² extends to a basis, and
subtracting the nearest multiple of it gives a sharp upper bound on
its length. All computations, including the projection, are integral.
-/

@[expose] public section
namespace Erdos699I3.Lattice

private def Q (e X z u t : ℤ) := e*u^2 + 3*(z*u+X*t)^2

private theorem minimum {e X : ℤ} (hx : 0 < X) (z : ℤ) :
    ∃ u t, 0 < Q e X z u t ∧ ∀ a b, 0 < Q e X z a b → Q e X z u t ≤ Q e X z a b := by
  classical
  let S (m : ℕ) := 0 < m ∧ ∃ u t, Q e X z u t = m
  have h : ∃ m, S m := by
    have ht : 0 < Q e X z 0 1 := by simp [Q]; positivity
    exact ⟨(Q e X z 0 1).toNat,by omega,0,1,by omega⟩
  obtain ⟨hp,u,t,heq⟩ := Nat.find_spec h
  refine ⟨u,t,by omega,?_⟩
  intro a b hb
  have hl := Nat.find_min' h (show S (Q e X z a b).toNat from ⟨by omega,a,b,by omega⟩)
  omega

private theorem primitive {e X z u t : ℤ} (hp : 0 < Q e X z u t)
    (hs : ∀ a b, 0 < Q e X z a b → Q e X z u t ≤ Q e X z a b) :
    u.gcd t = 1 := by
  have hg : 0 < u.gcd t := by
    by_contra! h
    obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [Q] at hp
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left u t
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right u t
  have he : Q e X z u t = (u.gcd t:ℤ)^2 * Q e X z a b := by
    calc
      _ = Q e X z ((u.gcd t:ℤ)*a) ((u.gcd t:ℤ)*b) := congrArg₂ (Q e X z) ha hb
      _ = _ := by unfold Q; ring
  have hm : 0 < Q e X z a b := pos_of_mul_pos_right (he ▸ hp) (sq_nonneg _)
  have hl := hs a b hm
  have ht : (u.gcd t:ℤ)^2 ≤ 1 := le_of_mul_le_mul_right (by rw [← he,one_mul]; exact hl) hm
  have : (u.gcd t:ℤ) ≤ 1 := by nlinarith only [ht]
  omega

private theorem nearest (L : ℤ) {H : ℤ} (hh : 0 < H) :
    ∃ d : ℤ, -H ≤ 2*(L-d*H) ∧ 2*(L-d*H) ≤ H := by
  let d := (2*L+H)/(2*H)
  have he : d*(2*H) + (2*L+H)%(2*H) = 2*L+H := Int.ediv_mul_add_emod _ _
  have hl := Int.emod_nonneg (2*L+H) (show 2*H ≠ 0 by omega)
  have hu := Int.emod_lt_of_pos (2*L+H) (show 0 < 2*H by omega)
  rw [show d*(2*H) = 2*(d*H) by ring] at he
  exact ⟨d,by omega,by omega⟩

private theorem companion {e X z u t : ℤ} (hp : 0 < Q e X z u t) (hg : u.gcd t = 1) :
    ∃ a b, u*b-t*a = 1 ∧
      (2*(e*u*a+3*(z*u+X*t)*(z*a+X*b)))^2 ≤ (Q e X z u t)^2 := by
  let a := -(u.gcdB t)
  let b := u.gcdA t
  have hd : u*b-t*a = 1 := by
    have h := Int.gcd_eq_gcd_ab u t
    rw [hg] at h
    simpa [a,b,sub_neg_eq_add] using h.symm
  obtain ⟨d,hl,hu⟩ := nearest (e*u*a+3*(z*u+X*t)*(z*a+X*b)) hp
  refine ⟨a-d*u,b-d*t,by linear_combination hd,?_⟩
  have he : e*u*(a-d*u)+3*(z*u+X*t)*(z*(a-d*u)+X*(b-d*t)) =
      e*u*a+3*(z*u+X*t)*(z*a+X*b)-d*Q e X z u t := by unfold Q; ring
  rw [he]
  exact sq_le_sq' hl hu

private theorem reduced {e X z u t : ℤ} (he : 0 < e) (hx : 0 < X)
    (hp : 0 < Q e X z u t)
    (hs : ∀ a b, 0 < Q e X z a b → Q e X z u t ≤ Q e X z a b) :
    (Q e X z u t)^2 ≤ 4*e*X^2 := by
  obtain ⟨a,b,hd,hl⟩ := companion hp (primitive hp hs)
  have hdet : u*(z*a+X*b)-(z*u+X*t)*a = X := by linear_combination X*hd
  have hb : 0 < Q e X z a b := by
    unfold Q
    by_cases ha : a = 0
    · subst a
      have hne : z*0+X*b ≠ 0 := by intro h; rw [h] at hdet; simp at hdet; omega
      have := sq_pos_of_ne_zero hne
      nlinarith only [this]
    · exact add_pos_of_pos_of_nonneg (mul_pos he (sq_pos_of_ne_zero ha)) (by positivity)
  have hi : Q e X z u t * Q e X z a b =
      (e*u*a+3*(z*u+X*t)*(z*a+X*b))^2 + 3*e*X^2 := by
    calc
      _ = (e*u*a+3*(z*u+X*t)*(z*a+X*b))^2 +
        3*e*(u*(z*a+X*b)-(z*u+X*t)*a)^2 := by unfold Q; ring
      _ = _ := by rw [hdet]
  have hm := mul_le_mul_of_nonneg_left (hs a b hb) hp.le
  nlinarith only [hi,hl,hm]

/-- Binary quadratic reduction in coordinates for the basis (1,z),(0,X). -/
theorem shortest {e X : ℤ} (he : 0 < e) (hx : 0 < X) (z : ℤ) :
    ∃ u t : ℤ, u.gcd t = 1 ∧ 0 < e*u^2 + 3*(z*u+X*t)^2 ∧
      (e*u^2 + 3*(z*u+X*t)^2)^2 ≤ 4*e*X^2 := by
  obtain ⟨u,t,hp,hs⟩ := minimum (e := e) hx z
  exact ⟨u,t,primitive hp hs,hp,reduced he hx hp hs⟩

theorem min_vector {e X z : ℤ} (he : 0 < e) (hx : 0 < X) (ho : ¬ 2 ∣ X)
    (hd : X ∣ e+3*z^2) :
    ∃ u v t k : ℤ, v = z*u+X*t ∧ (¬2 ∣ u ∨ ¬2 ∣ v) ∧
      0 < k ∧ k^2 ≤ 4*e ∧ e*u^2+3*v^2 = k*X := by
  obtain ⟨u,t,hp,hl,hb⟩ := shortest he hx z
  let v := z*u+X*t
  have hpar : ¬2 ∣ u ∨ ¬2 ∣ v := by
    by_contra! h
    have h2 : (2:ℤ) ∣ X*t := (dvd_add_right (dvd_mul_of_dvd_right h.1 z)).mp h.2
    have ht : (2:ℤ) ∣ t := (Int.prime_two.dvd_mul.mp h2).resolve_left ho
    have hh := Int.gcd_eq_gcd_ab u t
    rw [hp] at hh
    have h3 : (2:ℤ) ∣ 1 := by
      rw [show (1:ℤ) = u*u.gcdA t + t*u.gcdB t by simpa using hh]
      exact dvd_add (dvd_mul_of_dvd_left h.1 _) (dvd_mul_of_dvd_left ht _)
    omega
  have hm : X ∣ e*u^2+3*v^2 := by
    rw [show e*u^2+3*v^2 = (e+3*z^2)*u^2 + X*(6*z*u*t+3*X*t^2) by unfold v; ring]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := hm
  change 0 < e*u^2+3*v^2 at hl
  change (e*u^2+3*v^2)^2 ≤ 4*e*X^2 at hb
  rw [hk] at hl hb
  refine ⟨u,v,t,k,rfl,hpar,pos_of_mul_pos_right hl hx.le,?_,hk.trans (mul_comm _ _)⟩
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hx.ne')
  nlinarith only [hb]

end Erdos699I3.Lattice
