module

public import Erdos699.Eight025QuarticDegree
import all Erdos699.Eight025CubicValue

/-! # Integer coefficient estimates for the quartic interpolation -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Cubic025

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {A B C D : Tri} {t : ℕ} {a b c i : ℤ}

theorem root_bounds (ht : t ≤ 7) (h : A.good t) :
    A.total.natAbs ≤ 21 ∧ (pair A).natAbs ≤ 147 ∧ (triple A).natAbs ≤ 343 ∧
      (diff A).natAbs ≤ 588 := by
  unfold Tri.good at h
  have ha := cast (by omega : A.a ≤ 7)
  have hb := cast (by omega : A.b ≤ 7)
  have hc := cast (by omega : A.c ≤ 7)
  have hS : A.total.natAbs ≤ 21 := plus (plus ha hb) hc
  have hT : (pair A).natAbs ≤ 147 := plus (plus (mul ha hb) (mul ha hc)) (mul hb hc)
  have hQ : (A.total^2).natAbs ≤ 441 := by rw [pow_two]; exact mul hS hS
  exact ⟨hS,hT,mul (mul ha hb) hc,minus hT hQ⟩

theorem alpha_bound (ha : A.good 3) (hb : B.good 4) (hc : C.good 6) (hd : D.good 7) :
    (alpha A B C D).natAbs ≤ 2^16 := by
  have a := (root_bounds (by decide) ha).1
  have b := (root_bounds (by decide) hb).1
  have c := (root_bounds (by decide) hc).1
  have d := (root_bounds (by decide) hd).1
  unfold alpha
  omega

theorem beta_bound (hb : B.good 4) (hc : C.good 6) (hd : D.good 7) :
    (beta B C D).natAbs ≤ 2^16 := by
  have b := (root_bounds (by decide) hb).1
  have c := (root_bounds (by decide) hc).1
  have d := (root_bounds (by decide) hd).1
  unfold beta
  omega

theorem gamma_bound (ha : A.good 3) (hb : B.good 4) (hc : C.good 6) (hd : D.good 7) :
    (gamma A B C D).natAbs ≤ 2^16 := by
  have a := (root_bounds (by decide) ha).2.2.2
  have b := (root_bounds (by decide) hb).2.2.2
  have c := (root_bounds (by decide) hc).2.2.2
  have d := (root_bounds (by decide) hd).2.2.2
  unfold gamma
  omega

theorem shift_bound (ht : t ≤ 7) (h : A.good t) (hi : (i-3).natAbs ≤ 7)
    (ha : a.natAbs ≤ 2^16) (hb : b.natAbs ≤ 2^16) (hc : c.natAbs ≤ 2^16) :
    (shifted A a b c i).natAbs ≤ 2^22 :=
  (plus (plus (mul ha (root_bounds ht h).1) hb) (mul hi hc)).trans (by decide)

theorem square_bound (ht : t ≤ 7) (h : A.good t) (hi : (i-3).natAbs ≤ 7)
    (ha : a.natAbs ≤ 2^16) (hb : b.natAbs ≤ 2^16) (hc : c.natAbs ≤ 2^16) :
    (sqPart A a b c i).natAbs ≤ 2^26 :=
  (minus (mul ha (root_bounds ht h).2.2.2)
    (mul (plus hb (mul hi hc)) (root_bounds ht h).1)).trans (by decide)

private theorem at_origin (ht : t ≤ 7) (h : A.good t) (hi : (i-3).natAbs ≤ 7)
    (ha : a.natAbs ≤ 2^16) (hb : b.natAbs ≤ 2^16) (hc : c.natAbs ≤ 2^16) :
    (L A a b c i 0).natAbs ≤ 2^31 := by
  have h1 := shift_bound ht h hi ha hb hc
  have h2 := (root_bounds ht h).2.2.1
  have hz : L A a b c i 0 = shifted A a b c i * (-triple A) := by
    simp only [L, shifted, triple, Tri.P, zero_add, zero_sub,neg_mul, mul_neg,neg_neg]
  rw [hz]
  exact (mul h1 (show (-triple A).natAbs ≤ 343 by simpa only [Int.natAbs_neg] using h2)).trans
    (by decide)

theorem raw_zero (ha : A.good 3) (hb : B.good 4) (hc : C.good 6) (hd : D.good 7)
    (ha' : a.natAbs ≤ 2^16) (hb' : b.natAbs ≤ 2^16) (hc' : c.natAbs ≤ 2^16) :
    (raw A B C D a b c 0 0).natAbs ≤ 2^60 := by
  have h1 := at_origin (by decide) ha (by decide : ((3:ℤ)-3).natAbs ≤ 7) ha' hb' hc'
  have h2 := at_origin (by decide) hb (by decide : ((4:ℤ)-3).natAbs ≤ 7) ha' hb' hc'
  have h3 := at_origin (by decide) hc (by decide : ((6:ℤ)-3).natAbs ≤ 7) ha' hb' hc'
  have h4 := at_origin (by decide) hd (by decide : ((7:ℤ)-3).natAbs ≤ 7) ha' hb' hc'
  unfold raw
  apply (plus (minus (plus (mul (x:=1000) _ h1) (mul (x:=1000) _ h2))
    (mul (x:=1000) _ h3)) (mul (x:=1000) _ h4)).trans <;> decide

end Erdos699.Peaks.Eight.Quartic025
