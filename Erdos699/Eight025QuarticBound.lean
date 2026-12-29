module

public import Erdos699.Eight025QuarticCoeff
import all Erdos699.Eight025CubicValue
import Mathlib.Tactic.Ring

/-!
# Height of the two interpolating quartics

Subtract the leading cube from each interpolation node before applying
the triangle inequality. This keeps the remaining contribution from
the quadratic coefficient within degree four.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Cubic025

set_option Elab.async false
set_option maxHeartbeats 4000000

variable {A B C D : Tri} {n j t N : ℕ} {a b c i p q r : ℤ}

private theorem part_bound (ht : t ≤ 7) (h : A.good t) (hi : (i-3).natAbs ≤ 7)
    (ha : a.natAbs ≤ 2^16) (hb : b.natAbs ≤ 2^16) (hc : c.natAbs ≤ 2^16)
    (hl : 7 ≤ N) (hj : j ≤ N) : (lowPart A a b c i j).natAbs ≤ 2^33*N := by
  have hL := shift_bound ht h hi ha hb hc
  obtain ⟨_,hT,hU,_⟩ := root_bounds ht h
  have hS := mul hL hU
  apply (minus (mul (minus (mul hL hT) (mul ha hU)) (cast hj))
    (hS.trans (Nat.le_mul_of_pos_right _ (show 0 < N by omega)))).trans
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by decide)

private theorem node_bound (hp : 0 ≤ p ∧ p ≤ 7) (hq : 0 ≤ q ∧ q ≤ 7)
    (hr : 0 ≤ r ∧ r ≤ 7) (hl : 7 ≤ N) (hn : n ≤ N) :
    (node p q r n).natAbs ≤ N*N*N ∧ (node p q r n-(n:ℤ)^3).natAbs ≤ 21*N^2 := by
  have h1 : ((n:ℤ)-p).natAbs ≤ N := by omega
  have h2 : ((n:ℤ)-q).natAbs ≤ N := by omega
  have h3 : ((n:ℤ)-r).natAbs ≤ N := by omega
  refine ⟨mul (mul h1 h2) h3, ?_⟩
  rw [show node p q r n-(n:ℤ)^3 =
      (-p)*(n-q)*(n-r) + n*(-q)*(n-r) + n*n*(-r) by unfold node; ring]
  apply (plus (plus (mul (mul (by omega : (-p).natAbs ≤ 7) h2) h3)
    (mul (mul (cast hn) (by omega : (-q).natAbs ≤ 7)) h3))
    (mul (mul (cast hn) (cast hn)) (by omega : (-r).natAbs ≤ 7))).trans
  exact le_of_eq (by ring)

private theorem rem_bound (ht : t ≤ 7) (h : A.good t) (hi : (i-3).natAbs ≤ 7)
    (hp : 0 ≤ p ∧ p ≤ 7) (hq : 0 ≤ q ∧ q ≤ 7) (hr : 0 ≤ r ∧ r ≤ 7)
    (ha : a.natAbs ≤ 2^16) (hb : b.natAbs ≤ 2^16) (hc : c.natAbs ≤ 2^16)
    (hl : 7 ≤ N) (hn : n ≤ N) (hj : j ≤ N) :
    (remPart A i p q r a b c n j).natAbs ≤ 2^35*N^4 := by
  obtain ⟨hN,hN'⟩ := node_bound hp hq hr hl hn
  have hSQ := square_bound ht h hi ha hb hc
  have hL := part_bound ht h hi ha hb hc hl hj
  have hj2 : ((j:ℤ)^2).natAbs ≤ N^2 := by
    rw [Int.natAbs_pow]
    exact Nat.pow_le_pow_left (cast hj) _
  apply (plus (mul (mul hN' hSQ) hj2) (mul hN hL)).trans
  apply le_trans _ (Nat.mul_le_mul_right _ (show 21*2^26+2^33 ≤ 2^35 by decide))
  exact le_of_eq (by ring)

private theorem raw_bound (ha : A.good 3) (hb : B.good 4) (hc : C.good 6) (hd : D.good 7)
    (ha' : a.natAbs ≤ 2^16) (hb' : b.natAbs ≤ 2^16) (hc' : c.natAbs ≤ 2^16)
    (hz : a*gamma A B C D-b*alpha A B C D+c*beta B C D = 0)
    (hl : 7 ≤ N) (hn : n ≤ N) (hj : j ≤ N) :
    (raw A B C D a b c n j).natAbs ≤ 2^40*N^4 := by
  have h3 : 0 ≤ (3:ℤ) ∧ 3 ≤ (7:ℤ) := by decide
  have h4 : 0 ≤ (4:ℤ) ∧ 4 ≤ (7:ℤ) := by decide
  have h6 : 0 ≤ (6:ℤ) ∧ 6 ≤ (7:ℤ) := by decide
  have h7 : 0 ≤ (7:ℤ) ∧ 7 ≤ (7:ℤ) := by decide
  have a0 := rem_bound (by decide) ha (by decide : ((3:ℤ)-3).natAbs ≤ 7)
    h4 h6 h7 ha' hb' hc' hl hn hj
  have b0 := rem_bound (by decide) hb (by decide : ((4:ℤ)-3).natAbs ≤ 7)
    h3 h6 h7 ha' hb' hc' hl hn hj
  have c0 := rem_bound (by decide) hc (by decide : ((6:ℤ)-3).natAbs ≤ 7)
    h3 h4 h7 ha' hb' hc' hl hn hj
  have d0 := rem_bound (by decide) hd (by decide : ((7:ℤ)-3).natAbs ≤ 7)
    h3 h4 h6 ha' hb' hc' hl hn hj
  have hY : ((j:ℤ)^3).natAbs ≤ N^3 := by
    rw [Int.natAbs_pow]
    exact Nat.pow_le_pow_left (cast hj) _
  have h2 : (2:ℤ).natAbs ≤ 2 := le_rfl
  have h12 : (12:ℤ).natAbs ≤ 12 := le_rfl
  have hM := plus (plus (mul ha' (cast hj))
    (hb'.trans (Nat.le_mul_of_pos_right _ (show 0 < N by omega))))
    (mul (by omega : ((n:ℤ)-3).natAbs ≤ N) hc')
  rw [cancel_raw _ _ _ _ _ _ _ _ _ hz]
  apply (plus (minus (plus (minus (mul (mul h12 hM) hY) a0) (mul h2 b0)) (mul h2 c0)) d0).trans
  apply le_trans _ (Nat.mul_le_mul_right _ (show 12*(3*2^16)+6*2^35 ≤ 2^40 by decide))
  exact le_of_eq (by ring)

private theorem total_bound (ha : A.good 3) (hb : B.good 4) (hc : C.good 6) (hd : D.good 7)
    (ha' : a.natAbs ≤ 2^16) (hb' : b.natAbs ≤ 2^16) (hc' : c.natAbs ≤ 2^16)
    (hz : a*gamma A B C D-b*alpha A B C D+c*beta B C D = 0)
    (hl : 7 ≤ N) (hn : n ≤ N) (hj : j ≤ N) :
    (F A B C D a b c n j).natAbs ≤ 2^80*N^4 := by
  have hr : (R n).natAbs ≤ N^4 := by
    rw [show N^4 = N*N*N*N by ring]
    exact mul (mul (mul (by omega : ((n:ℤ)-3).natAbs ≤ N)
        (by omega : ((n:ℤ)-4).natAbs ≤ N)) (by omega : ((n:ℤ)-6).natAbs ≤ N))
      (by omega : ((n:ℤ)-7).natAbs ≤ N)
  have h := raw_bound ha hb hc hd ha' hb' hc' hz hl hn hj
  have h0 := raw_zero ha hb hc hd ha' hb' hc'
  apply (minus (mul (le_rfl : (504:ℤ).natAbs ≤ 504) h) (mul h0 hr)).trans
  rw [← mul_assoc, ← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by decide)

theorem first_at (ha : A.good 3) (hb : B.good 4) (hc : C.good 6) (hd : D.good 7)
    (hl : 7 ≤ N) (hn : n ≤ N) (hj : j ≤ N) :
    (first A B C D n j).natAbs ≤ 2^80*N^4 :=
  total_bound ha hb hc hd (by decide : (0:ℤ).natAbs ≤ 2^16) (beta_bound hb hc hd)
    (alpha_bound ha hb hc hd) (by ring) hl hn hj

theorem second_at (ha : A.good 3) (hb : B.good 4) (hc : C.good 6) (hd : D.good 7)
    (hl : 7 ≤ N) (hn : n ≤ N) (hj : j ≤ N) :
    (second A B C D n j).natAbs ≤ 2^80*N^4 :=
  total_bound ha hb hc hd (beta_bound hb hc hd) (by decide : (0:ℤ).natAbs ≤ 2^16)
    (show (-gamma A B C D).natAbs ≤ 2^16 by
      rw [Int.natAbs_neg]; exact gamma_bound ha hb hc hd) (by ring) hl hn hj

theorem first_bound (hij : 8 < j) (hj : j ≤ n/2)
    (ha : A.good 3) (hb : B.good 4) (hc : C.good 6) (hd : D.good 7) :
    (first A B C D n j).natAbs ≤ 2^80*n^4 :=
  first_at ha hb hc hd (by omega) le_rfl (by omega)

theorem second_bound (hij : 8 < j) (hj : j ≤ n/2)
    (ha : A.good 3) (hb : B.good 4) (hc : C.good 6) (hd : D.good 7) :
    (second A B C D n j).natAbs ≤ 2^80*n^4 :=
  second_at ha hb hc hd (by omega) le_rfl (by omega)

end Erdos699.Peaks.Eight.Quartic025
