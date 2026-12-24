module

public import Erdos699.CubicU961Ring

/-!
# The prime above two used in the split order

Modulo two the norm factors as x(x+y)(x+z). With x and x+z odd, an even
norm forces x+y even. Division by π preserves the two odd factors.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U961

private theorem pi_dvd {p : T} (ho : Odd p.1) (hs : Odd (p.1+p.2.2))
    (hn : (2:ℤ) ∣ norm p) :
    ∃ b : T, Odd b.1 ∧ Odd (b.1+b.2.2) ∧ p = mul pi b := by
  rcases p with ⟨x,y,z⟩
  change Odd x at ho
  change Odd (x+z) at hs
  have hh : (2:ℤ) ∣ norm (x,y,z) - x*(x+z)*(x+y) := by
    refine ⟨4*y^3+4*z^3-x^2*y-3*x^2*z-5*x*y^2-x*z^2-4*x*y*z+29*y^2*z+21*y*z^2,?_⟩
    simp only [norm]
    ring
  have hx := Int.odd_iff.mp ho
  have hz := Int.odd_iff.mp hs
  have he : (2:ℤ) ∣ x*(x+z)*(x+y) := by omega
  have hxy := (Int.prime_two.dvd_mul.mp he).resolve_left
    (fun h => by rcases Int.prime_two.dvd_mul.mp h with h|h <;> omega)
  obtain ⟨w,hw⟩ : (2:ℤ) ∣ y+4*z-x := by omega
  refine ⟨(-y,w,-z-2*w),Int.odd_iff.mpr (by dsimp; omega),
    Int.odd_iff.mpr (by dsimp; omega),?_⟩
  simp [mul,pi]
  omega

theorem norm_pi : norm pi = 2 := by decide

theorem pi_factor {p : T} {a : ℕ} (ho : Odd p.1) (hs : Odd (p.1+p.2.2))
    (hn : norm p = (2:ℤ)^a) : ∃ q : T, norm q = 1 ∧ p = mul (pow pi a) q := by
  induction a generalizing p with
  | zero =>
    rw [_root_.pow_zero] at hn
    exact ⟨p,hn,by rw [pow_zero,one_mul]⟩
  | succ a ih =>
    rw [_root_.pow_succ'] at hn
    obtain ⟨b,hbo,hbs,hb⟩ := pi_dvd ho hs ⟨_,hn⟩
    rw [hb,norm_mul,norm_pi] at hn
    obtain ⟨q,hq,hbq⟩ := ih hbo hbs (by omega)
    refine ⟨q,hq,?_⟩
    rw [hb,hbq,pow_succ,mul_comm (pow pi a) pi,mul_assoc]

end Erdos699I3.Hessian.U961
