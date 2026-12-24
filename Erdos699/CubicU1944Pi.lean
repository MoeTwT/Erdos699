module

public import Erdos699.CubicU1944Ring

/-!
# Removing π and the optional factor σ

Nonvanishing at θ = 1 modulo two rules out the repeated root.
The norm modulo three is the cube of the constant coordinate.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U1944

def away (q : T) : Prop := Odd (q.1+q.2.1+q.2.2)

private theorem off_after {b : T} (h : away (mul pi b)) : away b := by
  rcases b with ⟨x,y,z⟩
  simp only [away,mul,pi,Int.odd_iff] at *
  omega

private theorem parity : ∀ x y z : ZMod 2, x+y+z=1 →
    x^3-6*y^3+36*z^3-9*x*y^2+18*x^2*z+81*x*z^2+54*y*z^2+18*x*y*z = 0 →
    x=0 := by decide +kernel

private theorem pi_dvd {p : T} (ho : away p)
    (hn : (2:ℤ) ∣ norm p) : ∃ b : T, p = mul pi b := by
  rcases p with ⟨x,y,z⟩
  have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hn
  simp only [norm] at hm
  push_cast at hm
  obtain ⟨r,hr⟩ := ho
  change x+y+z=2*r+1 at hr
  have hh : (x:ZMod 2)+y+z=1 := by
    rw [← Int.cast_add,← Int.cast_add,hr]
    push_cast
    rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (parity _ _ _ hh hm)
  refine ⟨(25*w+9*y+6*z,-x-y,-3*w-y-z), ?_⟩
  simp [mul,pi]
  omega

theorem norm_pi : norm pi = 2 := by decide
theorem norm_sigma : norm sigma = 3 := by decide

private theorem sigma_dvd {p : T} (hn : norm p = 3) :
    ∃ b : T, norm b = 1 ∧ p = mul sigma b := by
  obtain ⟨x,y,z⟩ := p
  have hx : (3:ℤ) ∣ x^3 := by
    refine ⟨1+2*y^3-12*z^3+3*x*y^2-6*x^2*z-27*x*z^2-18*y*z^2-6*x*y*z,?_⟩
    simp only [norm] at hn
    linarith only [hn]
  obtain ⟨w,hw⟩ := Int.prime_three.dvd_of_dvd_pow hx
  let b : T := (-x-2*y-6*z,x+2*y+7*z,w+y+2*z)
  have hr : (x,y,z) = mul sigma b := by simp [mul,sigma,b]; omega
  rw [hr,norm_mul,norm_sigma] at hn
  exact ⟨b,by omega,hr⟩

def seed (s : Bool) : T := if s then sigma else one

theorem prime_factor {p : T} {a : ℕ} (s : Bool) (ho : away p)
    (hn : norm p = (2:ℤ)^a * (if s then 3 else 1)) :
    ∃ q : T, norm q = 1 ∧ p = mul (seed s) (mul (pow pi a) q) := by
  induction a generalizing p with
  | zero =>
    rw [_root_.pow_zero,_root_.one_mul] at hn
    cases s
    · exact ⟨p,hn,by rw [pow_zero,one_mul]; exact (one_mul p).symm⟩
    · obtain ⟨q,hq,hpq⟩ := sigma_dvd hn
      exact ⟨q,hq,by rw [pow_zero,one_mul]; exact hpq⟩
  | succ a ih =>
    rw [_root_.pow_succ',_root_.mul_assoc] at hn
    obtain ⟨b,hb⟩ := pi_dvd ho ⟨_,hn⟩
    rw [hb,norm_mul,norm_pi] at hn
    rw [hb] at ho
    obtain ⟨q,hq,hbq⟩ := ih (off_after ho) (by omega)
    refine ⟨q,hq,?_⟩
    rw [hb,hbq,pow_succ,mul_comm (pow pi a) pi,mul_assoc pi (pow pi a) q,
      ← mul_assoc pi (seed s),mul_comm pi (seed s),mul_assoc]

end Erdos699I3.Hessian.U1944
