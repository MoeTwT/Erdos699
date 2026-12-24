module

public import Erdos699.CubicUnitsRing

/-!
# Removing the power of the norm-two element

Modulo two, both defining cubics have a factor θ²+θ+1. A triple
vanishes on this factor exactly when all three coordinates have the same
parity. A primitive element of the form −x+yθ does not vanish there.
Every even norm in this complementary class therefore gives an exact
division by π, preserving the class.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Units

private def OffDiagonal (q : T) : Prop :=
  ¬ ((2:ℤ) ∣ q.1-q.2.1 ∧ (2:ℤ) ∣ q.2.1-q.2.2)

private theorem off_after {s : Bool} {b : T} (h : OffDiagonal (mul s (pi s) b)) :
    OffDiagonal b := by
  rcases b with ⟨x,y,z⟩
  cases s <;> simp [OffDiagonal,mul,pi] at * <;> omega

private theorem off_ZMod {x y z : ℤ} (h : OffDiagonal (x,y,z)) :
    ¬ ((x:ZMod 2) = y ∧ (y:ZMod 2) = z) := by
  rintro ⟨h₁,h₂⟩
  apply h
  change (2:ℤ) ∣ x-y ∧ (2:ℤ) ∣ y-z
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by rw [Int.cast_sub,h₁,sub_self]),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by rw [Int.cast_sub,h₂,sub_self])⟩

private theorem false_test : ∀ x y z : ZMod 2, ¬ (x=y ∧ y=z) →
    x^3+y^3+z^3-4*x*y^2+8*x^2*z+16*x*z^2-4*y*z^2-3*x*y*z = 0 →
    x+z-y=0 := by decide +kernel

private theorem true_test : ∀ x y z : ZMod 2, ¬ (x=y ∧ y=z) →
    x^3+4*y^3+16*z^3-x^2*y-5*x*y^2+11*x^2*z+33*x*z^2-4*y^2*z-20*y*z^2-7*x*y*z = 0 →
    x=0 := by decide +kernel

private theorem pi_dvd {s : Bool} {p : T} (ho : OffDiagonal p)
    (hn : (2:ℤ) ∣ norm s p) : ∃ b : T, p = mul s (pi s) b := by
  rcases p with ⟨x,y,z⟩
  have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hn
  have hh := off_ZMod ho
  cases s
  · simp only [norm, Bool.false_eq_true, ↓reduceIte] at hm
    push_cast at hm
    have hw : (2:ℤ) ∣ x+z-y := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      push_cast
      exact false_test _ _ _ hh hm
    obtain ⟨w,hw⟩ := hw
    refine ⟨(-x-w,-z-w,w), ?_⟩
    simp [mul,pi]
    omega
  · simp only [norm, ↓reduceIte] at hm
    push_cast at hm
    obtain ⟨r,hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (true_test _ _ _ hh hm)
    let w := r-y+2*z
    refine ⟨(-r-2*w,-z-w,w), ?_⟩
    simp [mul,pi,w]
    omega

theorem norm_pi (s : Bool) : norm s (pi s) = 2 := by cases s <;> decide

private theorem extract_pi {s : Bool} {p : T} {a : ℕ} (ho : OffDiagonal p)
    (hn : norm s p = (2:ℤ)^a) :
    ∃ q : T, norm s q = 1 ∧ p = mul s (pow s (pi s) a) q := by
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
    rw [hb,hbq,pow_succ,mul_comm s (pow s (pi s) a) (pi s),mul_assoc]

/-- No appeal to ideal factorization is needed for the normalized cubic equation. -/
theorem pi_factor {s : Bool} {x y : ℤ} {a : ℕ} (ho : Odd x ∨ Odd y)
    (hn : norm s (-x,y,0) = (2:ℤ)^a) :
    ∃ q : T, norm s q = 1 ∧ (-x,y,0) = mul s (pow s (pi s) a) q := by
  apply extract_pi _ hn
  change ¬ ((2:ℤ) ∣ -x-y ∧ (2:ℤ) ∣ y-0)
  rcases ho with h|h <;> have := Int.odd_iff.mp h <;> omega

end Erdos699I3.Hessian.Units
