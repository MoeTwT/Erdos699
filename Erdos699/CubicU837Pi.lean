module

public import Erdos699.CubicU837Ring

/-!
# Removing the power of the norm-two element

Modulo two, the defining cubic has a factor θ²+θ+1. A triple
vanishes on this factor exactly when all three coordinates have the same
parity. A primitive element of the form −x+yθ does not vanish there.
Every even norm in this complementary class therefore gives an exact
division by π, preserving the class.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U837

private def OffDiagonal (q : T) : Prop :=
  ¬ ((2:ℤ) ∣ q.1-q.2.1 ∧ (2:ℤ) ∣ q.2.1-q.2.2)

private theorem off_after {b : T} (h : OffDiagonal (mul pi b)) :
    OffDiagonal b := by
  rcases b with ⟨x,y,z⟩
  simp [OffDiagonal,mul,pi] at *
  omega

private theorem off_ZMod {x y z : ℤ} (h : OffDiagonal (x,y,z)) :
    ¬ ((x:ZMod 2) = y ∧ (y:ZMod 2) = z) := by
  rintro ⟨h₁,h₂⟩
  apply h
  change (2:ℤ) ∣ x-y ∧ (2:ℤ) ∣ y-z
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by rw [Int.cast_sub,h₁,sub_self]),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by rw [Int.cast_sub,h₂,sub_self])⟩

private theorem parity : ∀ x y z : ZMod 2, ¬ (x=y ∧ y=z) →
    x^3-y^3+z^3-6*x*y^2+12*x^2*z+36*x*z^2+6*y*z^2+3*x*y*z = 0 →
    x+y+z=0 := by decide +kernel

private theorem pi_dvd {p : T} (ho : OffDiagonal p)
    (hn : (2:ℤ) ∣ norm p) : ∃ b : T, p = mul pi b := by
  rcases p with ⟨x,y,z⟩
  have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hn
  have hh := off_ZMod ho
  simp only [norm] at hm
  push_cast at hm
  have hw : (2:ℤ) ∣ x+y+z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    push_cast
    exact parity _ _ _ hh hm
  obtain ⟨w,hw⟩ := hw
  refine ⟨(-w+y-z,3*w-5*y+8*z,-w+2*y-3*z), ?_⟩
  simp [mul,pi]
  omega

theorem norm_pi : norm pi = 2 := by decide

private theorem extract_pi {p : T} {a : ℕ} (ho : OffDiagonal p)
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

/-- No appeal to ideal factorization is needed for the normalized cubic equation. -/
theorem pi_factor {x y : ℤ} {a : ℕ} (ho : Odd x ∨ Odd y)
    (hn : norm (-x,y,0) = (2:ℤ)^a) :
    ∃ q : T, norm q = 1 ∧ (-x,y,0) = mul (pow pi a) q := by
  apply extract_pi _ hn
  change ¬ ((2:ℤ) ∣ -x-y ∧ (2:ℤ) ∣ y-0)
  rcases ho with h|h <;> have := Int.odd_iff.mp h <;> omega

end Erdos699I3.Hessian.U837
