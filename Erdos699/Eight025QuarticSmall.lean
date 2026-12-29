module

public import Erdos699.Eight025QuarticDivide

/-! # Bounding the quotient at the three small labels -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Cubic025

set_option Elab.async false
set_option maxHeartbeats 1500000

private theorem coordinates {A : Tri} {t : ℕ} (ha : A.good t) (ht : t ≤ 7) :
    0 ≤ A.total ∧ A.total ≤ 21 := by unfold Tri.good at ha; unfold Tri.total; omega

private theorem term_bound {A T : Tri} {s t : ℕ} {a b c i : ℤ} (ha : A.good 3)
    (ht : T.good t) (ht7 : t ≤ 7) (hs : s ≤ 3) (hi : 3 ≤ i ∧ i ≤ 7)
    (h1 : a.natAbs ≤ 2^16) (h2 : b.natAbs ≤ 2^16) (h3 : c.natAbs ≤ 2^16) :
    (term A T a b c i s).natAbs ≤ 2^40 := by
  have hA := coordinates ha (by decide)
  have hT := coordinates ht ht7
  have hp : (T.P s).natAbs ≤ 7*7*7 := by
    unfold Tri.good at ht
    unfold Tri.P
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have h4 : ((3-i)*a*(s+A.total)).natAbs ≤ 4*2^16*24 := by
    rw [Int.natAbs_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) h1) (by omega)
  have h5 : ((3-i)*c).natAbs ≤ 4*2^16 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by omega) h3
  have h6 : (b*(T.total-A.total)).natAbs ≤ 2^16*21 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul h2 (by omega)
  unfold term
  rw [Int.natAbs_mul]
  have hh := (Int.natAbs_add_le _ _).trans
    (Nat.add_le_add ((Int.natAbs_add_le _ _).trans (Nat.add_le_add h4 h5)) h6)
  exact (Nat.mul_le_mul hh hp).trans (by decide)

theorem residual_bound {A B C D : Tri} {s : ℕ} {a b c U V : ℤ} (ha : A.good 3)
    (hb : B.good 4) (hc : C.good 6) (hd : D.good 7) (hs : s ≤ 3)
    (h1 : a.natAbs ≤ 2^16) (h2 : b.natAbs ≤ 2^16) (h3 : c.natAbs ≤ 2^16)
    (hu : U.natAbs ≤ 2^60) (hv : V.natAbs ≤ 2^60) :
    (residual A B C D a b c U V 3 s).natAbs ≤ 2^100 := by
  have hA := coordinates ha (by decide)
  have h4 := term_bound (i:=4) ha hb (by decide) hs (by decide) h1 h2 h3
  have h6 := term_bound (i:=6) ha hc (by decide) hs (by decide) h1 h2 h3
  have h7 := term_bound (i:=7) ha hd (by decide) hs (by decide) h1 h2 h3
  have h8 : (((s:ℤ)+A.total)*U).natAbs ≤ 24*2^60 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by omega) hu
  unfold residual
  omega

end Erdos699.Peaks.Eight.Quartic025
