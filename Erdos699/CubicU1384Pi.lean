module

public import Erdos699.CubicU1384Ring

/-!
# Exact division over the simple root modulo two

The parity of the constant term excludes the repeated root. It is
preserved by division by π whenever the norm is even.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U1384

def away (q : T) : Prop := Odd q.1

private theorem off_after {b : T} (h : away (mul pi b)) : away b := by
  rcases b with ⟨x,y,z⟩
  simp only [away,mul,pi,Int.odd_iff] at *
  omega

private theorem parity : ∀ x y z : ZMod 2, x=1 →
    x^3-2*y^3+4*z^3+5*x^2*y-2*x*y^2+29*x^2*z+24*x*z^2-10*y^2*z+4*y*z^2-4*x*y*z = 0 → x+y+z=0 := by decide +kernel

private theorem pi_dvd {p : T} (ho : away p)
    (hn : (2:ℤ) ∣ norm p) : ∃ b : T, p = mul pi b := by
  rcases p with ⟨x,y,z⟩
  have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hn
  simp only [norm] at hm
  push_cast at hm
  obtain ⟨r,hr⟩ := ho
  change x=2*r+1 at hr
  have hh : (x:ZMod 2)=1 := by
    rw [hr]
    push_cast
    rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
  have he : (2:ℤ) ∣ x+y+z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    push_cast
    exact parity _ _ _ hh hm
  obtain ⟨w,hw⟩ := he
  refine ⟨(x+2*w-2*y,z-6*w+6*y,w-y), ?_⟩
  simp [mul,pi]
  omega

theorem norm_pi : norm pi = 2 := by decide

theorem extract_pi {p : T} {a : ℕ} (ho : away p)
    (hn : norm p = (2:ℤ)^a) :
    ∃ q : T, norm q = 1 ∧ p = mul (pow pi a) q := by
  induction a generalizing p with
  | zero =>
    rw [_root_.pow_zero] at hn
    exact ⟨p,hn,by rw [pow_zero,one_mul]⟩
  | succ a ih =>
    rw [_root_.pow_succ'] at hn
    obtain ⟨b,hb⟩ := pi_dvd ho ⟨_,hn⟩
    rw [hb,norm_mul,norm_pi] at hn
    rw [hb] at ho
    obtain ⟨q,hq,hbq⟩ := ih (off_after ho) (by omega)
    refine ⟨q,hq,?_⟩
    rw [hb,hbq,pow_succ,mul_comm (pow pi a) pi,mul_assoc]

end Erdos699I3.Hessian.U1384
