module

public import Erdos699.EightJointBand
public import Mathlib.Data.Fintype.Prod

/-!
# Primitive directions for two column digits

When the first digit vanishes, its prime power divides the first column
itself. The other digit pairs lie on just 36 rays. Multiples along one
ray cost a single common factor of 420 across the entire product.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm.Rays
open Finset

set_option Elab.async false
set_option maxHeartbeats 1600000

abbrev DigitPair := Fin 8 × Fin 8

def directions : Finset DigitPair :=
  univ.filter fun z => 0 < z.1.val ∧ Nat.Coprime z.1.val z.2.val

theorem count : directions.card = 36 := by decide +kernel

private def reduced (r s : Fin 8) : DigitPair :=
  (⟨r.val / Nat.gcd r.val s.val, lt_of_le_of_lt (Nat.div_le_self _ _) r.isLt⟩,
   ⟨s.val / Nat.gcd r.val s.val, lt_of_le_of_lt (Nat.div_le_self _ _) s.isLt⟩)

private theorem reduce :
    ∀ r s : Fin 8, 0 < r.val →
      reduced r s ∈ directions ∧ Nat.gcd r.val s.val ∣ 420 ∧
      r.val = Nat.gcd r.val s.val * (reduced r s).1.val ∧
      s.val = Nat.gcd r.val s.val * (reduced r s).2.val := by decide +kernel

def det (a b : ℕ) (z : DigitPair) : ℕ :=
  ((a:ℤ)*z.2.val - (b:ℤ)*z.1.val).natAbs

def product (a b : ℕ) := ∏ z ∈ directions, det a b z

variable {a b q r s j k : ℕ}

theorem product_le (hab : a ≤ b) : product a b ≤ (7*b)^36 := by
  refine (prod_le_pow_card directions (det a b) (7*b) ?_).trans_eq (by rw [count])
  intro z _
  have hv : 0 ≤ (a:ℤ)*z.2.val := mul_nonneg (by omega) (by omega)
  have hu : 0 ≤ (b:ℤ)*z.1.val := mul_nonneg (by omega) (by omega)
  have hv' : (a:ℤ)*z.2.val ≤ (b:ℤ)*7 := mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have hu' : (b:ℤ)*z.1.val ≤ (b:ℤ)*7 := mul_le_mul le_rfl (by omega) (by omega) (by omega)
  unfold det
  omega

theorem product_dvd (hr : r < 8) (hs : s < 8) (hr' : 0 < r)
    (hd : (q:ℤ) ∣ (a:ℤ)*s - (b:ℤ)*r) : q ∣ 420 * product a b := by
  let z := reduced ⟨r,hr⟩ ⟨s,hs⟩
  obtain ⟨hz,hg,h₁,h₂⟩ := reduce ⟨r,hr⟩ ⟨s,hs⟩ hr'
  have hx : r = Nat.gcd r s * z.1.val := h₁
  have hy : s = Nat.gcd r s * z.2.val := h₂
  have he : (q:ℤ) ∣ (Nat.gcd r s:ℤ)*((a:ℤ)*z.2.val - (b:ℤ)*z.1.val) := by
    convert hd using 1
    conv_rhs => lhs; rhs; rw [hy]
    conv_rhs => rhs; rhs; rw [hx]
    push_cast
    ring
  have hd' : q ∣ Nat.gcd r s * det a b z := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, det] using Int.natAbs_dvd_natAbs.mpr he
  exact hd'.trans (Nat.mul_dvd_mul hg (dvd_prod_of_mem (det a b) hz))

theorem product_pos (ha : 0 < a) (he : a*k = b*j)
    (hne : ∀ z ∈ directions, z.1.val*k ≠ z.2.val*j) : 0 < product a b := by
  refine prod_pos fun z hz => Int.natAbs_pos.mpr fun hd => hne z hz ?_
  have hu : a*z.2.val = b*z.1.val := by exact_mod_cast sub_eq_zero.mp hd
  apply Nat.eq_of_mul_eq_mul_left ha
  calc
    _ = z.1.val*(a*k) := by ring
    _ = (b*z.1.val)*j := by rw [he]; ring
    _ = _ := by rw [← hu]; ring

end Erdos699.Peaks.Eight.JointForm.Rays
