module

public import Erdos699.CubicHessian
public import Erdos699.CubicCoverConvergent
import all Erdos699.CubicHessian

/-!
# The Hessian at the distinguished power-of-two column

Keep the value of the quadratic Hessian at the second coordinate of the
integral cubic from CubicHessian. The second square of the cubic cover then
descends through both possible normalizing factors, 1 and 3.
-/

@[expose] public section
namespace Erdos699I3.Hessian

/-- A refinement of `associate` retaining the Hessian value in the original
direction. The construction uses the same integral change of variables. -/
theorem associate_with_C {n j C : ℕ} (m : Form.Model n j)
    (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (D : Cover.Data m.G m.N m.X C m.q) :
    ∃ (a d e : ℕ) (f : Binary), (d=1 ∨ d=3) ∧ m.N=d*2^a ∧ 36 ≤ a ∧
      d^4*e=C ∧ f.disc=e ∧ f.Nonzero ∧ Odd f.c ∧ f.d = -(2^a:ℤ) ∧
      Witness e ∧ 229 ≤ e ∧ (Odd m.G → 568 ≤ e) ∧ (d : ℤ)^2*f.C = 3*m.X := by
  have h0 : cpart n ∣ j := by
    simpa using cpart_dvd_prod (k := 0) (by norm_num) (by omega) (show j ≤ n by omega) hg
  have h3j : (3:ℤ) ∣ m.N → ¬(3:ℤ) ∣ (m.G:ℤ)*m.J := by
    intro h
    rw [show (m.G:ℤ)*m.J=j by exact_mod_cast m.col.symm]
    exact_mod_cast unit_col m.row m.gcd (by omega) h0 (by exact_mod_cast h)
  have h3x : (3:ℤ) ∣ m.N → (3:ℤ) ∣ m.X := by
    intro h
    exact_mod_cast (D.three (by exact_mod_cast h)).2
  have hlarge := size D m.row (i3_large_row hj hjn hg).2
  have h8 := Cover.eight m.support (by omega)
  have hN : (m.N:ℤ) ≠ 0 := by omega
  have hm : (m.N:ℤ)^2 ∣ 3*(m.J:ℤ)^3-3*m.X*m.J+m.q := by
    simpa [Form.Model.form] using Form.lattice m 1 0
  obtain ⟨d,f,hd,hc,ht,hf⟩ := raw hN (by exact_mod_cast h8) (by exact_mod_cast m.odd)
    m.left m.right hm (by exact_mod_cast Form.three_dvd_q m hj hjn hg) h3j h3x
  obtain ⟨hds,a,ha⟩ := split hd m.support
  have hd0 : (d : ℤ) ≠ 0 := by omega
  have hdsc : (d:ℤ)^4*f.disc = C := binary_disc hN (by exact_mod_cast D.eqn) hf
  have hfp : 0 < f.disc := pos_of_mul_pos_right
    (show 0 < (d:ℤ)^4*f.disc by rw [hdsc]; exact_mod_cast D.cpos) (by positivity)
  let e := f.disc.toNat
  have he : f.disc = e := (Int.toNat_of_nonneg hfp.le).symm
  have he0 : 0 < e := by omega
  have heq : d^4*e = C := by rw [he] at hdsc; exact_mod_cast hdsc
  have hne : f.Nonzero := by
    apply binary_nonzero hN hf
    intro r u hu
    exact Form.nonzero m hj hjn hg r u hu
  have hw := f.witness he0 he hc ht hne
  have hres := residues hds heq (D.mod_eight h8 m.oddX)
  obtain ⟨h229,h568⟩ := hw.bounds hres.1
  refine ⟨a,d,e,f,hds,ha,?_,heq,he,hne,hc,?_,hw,h229,fun h => h568 (hres.2 h),?_⟩
  · apply Nat.succ_le_of_lt
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rcases hds with rfl|rfl <;> omega
  · have htail := congrArg Binary.d hf
    simp only [Binary.change,Binary.scale,Binary.eval,original] at htail
    have ha' : (m.N:ℤ) = d*(2:ℤ)^a := by exact_mod_cast ha
    apply mul_left_cancel₀ (show 3*(d:ℤ)*(m.N:ℤ)^2 ≠ 0 by positivity)
    linear_combination -htail - 3*(m.N:ℤ)^2*ha'
  · have hh := congrArg Binary.C hf
    rw [Binary.change_C] at hh
    simp only [Binary.A,Binary.B,Binary.C,original,Binary.scale] at hh
    apply mul_left_cancel₀ (show 9*(m.N:ℤ)^4 ≠ 0 by positivity)
    unfold Binary.C
    linear_combination -hh

namespace Binary

variable {G N X C q d e a : ℕ}

/-- The square root after normalization is integral, including when d = 3.
Its half gives the exact remainder at all powers of two up to 2a−2. -/
theorem square_lift (f : Binary) (D : Cover.Data G N X C q)
    (hd : d=1 ∨ d=3) (hN : N=d*2^a) (ha : 1 ≤ a) (he : d^4*e=C)
    (hz : (d:ℤ)^2*f.C = 3*X) :
    ∃ v : ℤ, f.C*(f.C^2+3*(e:ℤ)) - v^2 = 27*(e:ℤ)*(2^(a-1):ℤ)^2 ∧
      4*f.C^3 - 27*(e:ℤ)*(2^a:ℤ)^2 + 12*(e:ℤ)*f.C = (2*v)^2 := by
  obtain ⟨T,ht,-⟩ := D.second_square
  have hc := D.eqn
  zify at hc ht hN he
  let W : ℤ := 4*f.C^3 - 27*(e:ℤ)*(2^a:ℤ)^2 + 12*(e:ℤ)*f.C
  have hw : ((d:ℤ)^3)^2*W = (3*(T:ℤ))^2 := by
    calc
      _ = 4*((d:ℤ)^2*f.C)^3 - 27*((d:ℤ)^4*e)*(d*2^a:ℤ)^2 +
          12*((d:ℤ)^4*e)*((d:ℤ)^2*f.C) := by unfold W; ring
      _ = _ := by
        rw [hz,he,← hN]
        linear_combination 27*hc - 9*ht
  obtain ⟨w,hw'⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show ((d:ℤ)^3)^2 ∣ (3*(T:ℤ))^2 from ⟨W,hw.symm⟩)
  have hd0 : (d:ℤ) ≠ 0 := by omega
  have hW : W = w^2 := by
    rw [hw',mul_pow] at hw
    exact mul_left_cancel₀ (by positivity : ((d:ℤ)^3)^2 ≠ 0) hw
  have hp : (2:ℤ)^a = 2*2^(a-1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
  have hw2 : w^2 = 4*(f.C*(f.C^2+3*(e:ℤ))-27*(e:ℤ)*(2^(a-1):ℤ)^2) := by
    rw [← hW]
    unfold W
    rw [hp]
    ring
  obtain ⟨v,hv⟩ := Int.prime_two.dvd_of_dvd_pow (show (2:ℤ) ∣ w^2 by omega)
  rw [hv] at hW hw2
  exact ⟨v,by linarith only [hw2],hW⟩

/-- Necessary square tests for every discriminant of a bad cubic column. -/
theorem square_conditions (f : Binary) (D : Cover.Data G N X C q)
    (hd : d=1 ∨ d=3) (hN : N=d*2^a) (ha : 36 ≤ a) (he : d^4*e=C)
    (ho : Odd f.c) (hf : f.d=-(2^a:ℤ)) (hz : (d:ℤ)^2*f.C = 3*X) :
    f.C % 8 = 1 ∧ (∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*(e:ℤ))-y^2) ∧
    (∃ y : ℤ, 4*f.C^3-27*(e:ℤ)*(2^a:ℤ)^2+12*(e:ℤ)*f.C=y^2) := by
  obtain ⟨v,hv,hw⟩ := f.square_lift D hd hN (by omega) he hz
  refine ⟨?_,⟨v,?_⟩,⟨2*v,hw⟩⟩
  · have h8 : (8:ℤ) ∣ f.d := by
      rw [hf]
      exact dvd_neg.mpr (pow_dvd_pow 2 (show 3 ≤ a by omega))
    have hh := h8.mul_left (3*f.b)
    have hs := odd_sq _ ho
    unfold Binary.C
    omega
  · rw [hv]
    exact (pow_dvd_pow_of_dvd (pow_dvd_pow (2:ℤ) (show 3 ≤ a-1 by omega)) 2).mul_left _

end Binary
end Erdos699I3.Hessian
