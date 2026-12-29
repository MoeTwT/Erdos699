module

public import Erdos699.Eight025Cubic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-!
# The nine prescribed points and the congruence of the cubic
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {n j r s t u v w : ℕ} {A B : Tri} {e f g : ℕ}

theorem Tri.root {T : Tri} (x : ℕ) (hx : x ∈ ({T.a,T.b,T.c} : Finset ℕ)) : T.P x = 0 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl <;> simp [Tri.P]

theorem roots_t (x : ℕ) (hx : x ∈ ({A.a,A.b,A.c} : Finset ℕ)) :
    F t u v w A B e f g t x = 0 := by simp [F, eval, D, H, Tri.root x hx]

theorem roots_u (x : ℕ) (hx : x ∈ ({B.a,B.b,B.c} : Finset ℕ)) :
    F t u v w A B e f g u x = 0 := by simp [F, eval, D, H, Tri.root x hx]

theorem root_e : F t u v w A B e f g w e = 0 := by
  unfold F eval coeff
  dsimp only
  ring

theorem root_f : F t u v w A B e f g w f = 0 := by
  unfold F eval coeff
  dsimp only
  ring

theorem root_g : F t u v w A B e f g v g = 0 := by
  unfold F eval coeff
  dsimp only
  ring

theorem grid_dvd (hr : r ≤ n) (hs : s ≤ j) :
    ((Nat.gcd (n-r) (j-s) : ℕ) : ℤ) ∣ F t u v w A B e f g n j - F t u v w A B e f g r s := by
  let d : ℤ := Nat.gcd (n-r) (j-s)
  have hx : (r : ℤ) ≡ n [ZMOD d] := by
    rw [Int.modEq_iff_dvd, ← Int.ofNat_sub hr]
    unfold d
    exact_mod_cast Nat.gcd_dvd_left (n-r) (j-s)
  have hy : (s : ℤ) ≡ j [ZMOD d] := by
    rw [Int.modEq_iff_dvd, ← Int.ofNat_sub hs]
    unfold d
    exact_mod_cast Nat.gcd_dvd_right (n-r) (j-s)
  have same (x : ℤ) : x ≡ x [ZMOD d] := Int.ModEq.refl _
  have hp (T : Tri) : T.P s ≡ T.P j [ZMOD d] :=
    ((hy.sub (same _)).mul (hy.sub (same _))).mul (hy.sub (same _))
  have hh : H t u A B r s ≡ H t u A B n j [ZMOD d] :=
    (((same _).sub hx).mul (hp A)).add ((hx.sub (same _)).mul (hp B))
  have hd : D t u r ≡ D t u n [ZMOD d] := (hx.sub (same _)).mul (hx.sub (same _))
  exact Int.modEq_iff_dvd.mp (((same _).mul hh).add
    (hd.mul (((same _).add ((same _).mul hx)).add ((same _).mul hy))))

theorem leading_ne (ho : ordering t u v w) (hef : e < f) :
    (coeff t u v w A B e f g).K ≠ 0 := by
  have hvt : (v : ℤ) ≠ t := by unfold ordering at ho; omega
  have hvu : (v : ℤ) ≠ u := by unfold ordering at ho; omega
  have hwt : (w : ℤ) ≠ t := by unfold ordering at ho; omega
  have hwu : (w : ℤ) ≠ u := by unfold ordering at ho; omega
  have hvw : (v : ℤ) ≠ w := by unfold ordering at ho; omega
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hwt) (sub_ne_zero.mpr hwu))
    (mul_ne_zero (sub_ne_zero.mpr hvt) (sub_ne_zero.mpr hvu)))
    (sub_ne_zero.mpr (by omega : (f : ℤ) ≠ e))) (sub_ne_zero.mpr hvw)

end Erdos699.Peaks.Eight.Cubic025
