module

public import Erdos699.Eight025Quartic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Dividing a combination of the two quartics by X − 3

On the row X = 3 the second polynomial is (Y + S₃) times the first.
Thus their indicated difference has an exact polynomial quotient.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Cubic025

set_option Elab.async false
set_option maxHeartbeats 3500000

def term (A T : Tri) (a b c i Y : ℤ) : ℤ :=
  ((3-i)*a*(Y+A.total)+(3-i)*c+b*(T.total-A.total))*T.P Y

def residual (A B C D : Tri) (a b c U V X Y : ℤ) : ℤ :=
  504*(2*(X-6)*(X-7)*term A B a b c 4 Y -
       2*(X-4)*(X-7)*term A C a b c 6 Y +
         (X-4)*(X-6)*term A D a b c 7 Y) -
  (V-(Y+A.total)*U)*(X-4)*(X-6)*(X-7)

def quotient (A B C D : Tri) (X Y : ℤ) : ℤ :=
  residual A B C D (alpha A B C D) (beta B C D) (gamma A B C D)
    (raw A B C D 0 (beta B C D) (alpha A B C D) 0 0)
    (raw A B C D (beta B C D) 0 (-gamma A B C D) 0 0) X Y

private theorem divide_raw (A B C D : Tri) (a b c X Y : ℤ) :
    raw A B C D b 0 (-c) X Y - (Y+A.total)*raw A B C D 0 b a X Y =
      (X-3)*(2*(X-6)*(X-7)*term A B a b c 4 Y -
       2*(X-4)*(X-7)*term A C a b c 6 Y +
         (X-4)*(X-6)*term A D a b c 7 Y) := by
  unfold raw L term
  ring

theorem quotient_zero {n j : ℕ} {A B C D : Tri} (hij : 8 < j) (hj : j ≤ n/2)
    (h1 : first A B C D n j = 0) (h2 : second A B C D n j = 0) :
    quotient A B C D n j = 0 := by
  have h : second A B C D n j - ((j:ℤ)+A.total)*first A B C D n j =
      ((n:ℤ)-3)*quotient A B C D n j := by
    unfold first second F R quotient residual
    have hd := divide_raw A B C D (alpha A B C D) (beta B C D) (gamma A B C D) n j
    linear_combination 504 * hd
  rw [h1,h2,mul_zero,sub_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by omega)

theorem quotient_dvd {n j s : ℕ} (A B C D : Tri) (hn : 3 ≤ n) (hs : s ≤ j) :
    ((Nat.gcd (n-3) (j-s) : ℕ) : ℤ) ∣ quotient A B C D n j - quotient A B C D 3 s := by
  let g : ℤ := Nat.gcd (n-3) (j-s)
  have hx : (3 : ℤ) ≡ n [ZMOD g] := by
    rw [Int.modEq_iff_dvd,show (3:ℤ) = ((3:ℕ):ℤ) by rfl, ← Int.ofNat_sub hn]
    unfold g
    exact_mod_cast Nat.gcd_dvd_left (n-3) (j-s)
  have hy : (s : ℤ) ≡ j [ZMOD g] := by
    rw [Int.modEq_iff_dvd, ← Int.ofNat_sub hs]
    unfold g
    exact_mod_cast Nat.gcd_dvd_right (n-3) (j-s)
  have same (x : ℤ) : x ≡ x [ZMOD g] := Int.ModEq.refl _
  have ht (T : Tri) (a b c i : ℤ) :
      term A T a b c i s ≡ term A T a b c i j [ZMOD g] :=
    ((((same _).mul (hy.add (same _))).add (same _)).add (same _)).mul
      (((hy.sub (same _)).mul (hy.sub (same _))).mul (hy.sub (same _)))
  have hd (a b c U V : ℤ) :
      residual A B C D a b c U V 3 s ≡ residual A B C D a b c U V n j [ZMOD g] := by
    have m (i : ℤ) := hx.sub (same i)
    have k (T : Tri) (i l r : ℤ) :=
      (((same 2).mul (m l)).mul (m r)).mul (ht T a b c i)
    exact ((same 504).mul (((k B 4 6 7).sub (k C 6 4 7)).add
      (((m 4).mul (m 6)).mul (ht D a b c 7)))).sub
        (((((same V).sub ((hy.add (same _)).mul (same U))).mul (m 4)).mul (m 6)).mul (m 7))
  exact Int.modEq_iff_dvd.mp (hd _ _ _ _ _)

end Erdos699.Peaks.Eight.Quartic025
