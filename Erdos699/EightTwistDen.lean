module

public import Erdos699.EightTwist
import all Erdos699.EightKrawtchoukDen
import all Erdos699.EightKrawtchoukSize

/-!
# Nonvanishing of the cubic coefficient

If the reduced denominator b divides both specializations at b=0, it
divides an absolute, nonzero product of nine small integers.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Twist
open Krawtchouk Finset

set_option maxHeartbeats 1800000

private def phi (z : ℤ) := E (-z) (-2) 1

private theorem phi_congr {x y q : ℤ} (h : x ≡ y [ZMOD q]) :
    phi x ≡ phi y [ZMOD q] := by
  have he : ∀ a b c a' b' c' : ℤ, a ≡ a' [ZMOD q] → b ≡ b' [ZMOD q] →
      c ≡ c' [ZMOD q] → E a b c ≡ E a' b' c' [ZMOD q] := by
    intro a b c a' b' c' ha hb hc
    exact ((((((ha.pow 3).mul_left 315).sub (((ha.pow 2).mul_left 2205).mul hb)).add
      ((ha.mul_left 5040).mul (hb.pow 2))).add ((ha.mul_left 315).mul hc)).sub
      ((hb.pow 3).mul_left 3836)).sub ((hb.mul_left 378).mul hc)
  exact he _ _ _ _ _ _ h.neg (.refl _) (.refl _)

private theorem fixed_bound {n : ℤ} {b : ℕ}
    (h1 : (b:ℤ) ∣ (5-n) * ∏ t ∈ range 8, (n-t))
    (h2 : (b:ℤ) ∣ phi n) : b ≤ 2^128 := by
  have hdiff (i : ℤ) : n-i ∣ phi i-phi n :=
    Int.modEq_iff_dvd.mp (phi_congr (Int.modEq_iff_dvd.mpr (dvd_neg.mp
      (show n-i ∣ -(i-n) by rw [neg_sub]))))
  have hq (i : ℤ) : phi i-phi n ≡ phi i [ZMOD (b:ℤ)] := by
    simpa only [sub_zero] using ((Int.ModEq.refl (n:=(b:ℤ)) (phi i)).sub
      (Int.modEq_zero_iff_dvd.mpr h2))
  have aux (l : ℕ) : (∏ t ∈ range l, (n-t)) ∣ (∏ t ∈ range l, (phi t-phi n)) ∧
      (∏ t ∈ range l, (phi t-phi n)) ≡ (∏ t ∈ range l, phi t) [ZMOD (b:ℤ)] := by
    induction l with
    | zero => simp
    | succ l ih =>
      simp only [prod_range_succ]
      exact ⟨mul_dvd_mul ih.1 (hdiff _),ih.2.mul (hq _)⟩
  have hd5 : 5-n ∣ phi 5-phi n := by rw [← neg_sub n 5,neg_dvd]; exact hdiff 5
  have hp := (((hq 5).mul (aux 8).2).dvd_iff).mp (h1.trans (mul_dvd_mul hd5 (aux 8).1))
  have hq' : b ∣ (phi 5 * ∏ t ∈ range 8, phi t).natAbs := Int.natAbs_dvd_natAbs.mpr hp
  exact (Nat.le_of_dvd (by decide +kernel) hq').trans (by decide +kernel)

private theorem specialize (a n : ℤ) :
    H (-a*n) (-2*a) (a^2) n = a^9 * ((5-n) * ∏ t ∈ range 8, (n-t)) := by
  have h (l : ℕ) : seq (-a*n) (-2*a) (a^2) n l = (-a)^l * ∏ t ∈ range l, (n-t) := by
    rw [show -2*a = -a + -a by ring, show a^2 = -a * -a by ring]
    induction l with
    | zero => simp [seq]
    | succ l ih =>
      rw [equal_step, ih, prod_range_succ, pow_succ]
      ring
  rw [H, h 8, h 7, show (8:ℕ) = 7+1 by decide,prod_range_succ]
  push_cast
  ring

private theorem cancel {a b : ℕ} {m : ℕ} {y : ℤ} (hc : a.Coprime b)
    (h : (b:ℤ) ∣ (a:ℤ)^m*y) : (b:ℤ) ∣ y := by
  have hh := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast] at hh
  exact Int.natAbs_dvd_natAbs.mp ((hc.pow_left m).symm.dvd_of_dvd_mul_left hh)

theorem small {n j a b : ℕ} (hc : a.Coprime b) {A B C : ℤ}
    (hA : A = (b:ℤ)*j - (a:ℤ)*n)
    (hB : B = (b:ℤ)-2*a) (hC : C = ((b:ℤ)-a)*(-a))
    (hH : H A B C n = 0) (hE : E A B C = 0) : b ≤ 2^128 := by
  let q : ℤ := b
  have hq : (b:ℤ) ≡ 0 [ZMOD q] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have ha : A ≡ -(a:ℤ)*n [ZMOD q] := by
    rw [hA]
    convert (hq.mul_right (j:ℤ)).sub (Int.ModEq.refl ((a:ℤ)*n)) using 1
    ring
  have hb : B ≡ -2*(a:ℤ) [ZMOD q] := by
    rw [hB]
    convert hq.sub (Int.ModEq.refl (2*(a:ℤ))) using 1
    ring
  have hd : C ≡ (a:ℤ)^2 [ZMOD q] := by
    rw [hC]
    convert (hq.sub (Int.ModEq.refl (a:ℤ))).mul_right (-(a:ℤ)) using 1
    ring
  have hs (l : ℕ) : seq A B C n l ≡ seq (-(a:ℤ)*n) (-2*(a:ℤ)) ((a:ℤ)^2) n l [ZMOD q] :=
    (Mixed.rec_seq (v:=1) (Mixed.row ha) (Mixed.row hb) (Mixed.row hd)
      (Mixed.const (n:ℤ)) l).left
  have hh : H A B C n ≡ H (-(a:ℤ)*n) (-2*(a:ℤ)) ((a:ℤ)^2) n [ZMOD q] :=
    ((ha.sub (hb.mul_left 2)).mul (hs 8)).sub ((hd.mul_right _).mul (hs 7))
  have he : E A B C ≡ E (-(a:ℤ)*n) (-2*(a:ℤ)) ((a:ℤ)^2) [ZMOD q] :=
    ((((((ha.pow 3).mul_left 315).sub (((ha.pow 2).mul_left 2205).mul hb)).add
      ((ha.mul_left 5040).mul (hb.pow 2))).add ((ha.mul_left 315).mul hd)).sub
      ((hb.pow 3).mul_left 3836)).sub ((hb.mul_left 378).mul hd)
  rw [hH,specialize] at hh
  rw [hE,show E (-(a:ℤ)*n) (-2*(a:ℤ)) ((a:ℤ)^2) = (a:ℤ)^3*phi n by
    unfold phi E; ring] at he
  exact fixed_bound (cancel hc (Int.modEq_zero_iff_dvd.mp hh.symm))
    (cancel hc (Int.modEq_zero_iff_dvd.mp he.symm))

end Erdos699.Peaks.Eight.Twist

/-!
# The archimedean inequalities for the cancelled moment

Set W = max(b, |bj-an|) and U = n|C|. A zero of H forces its cubic
coefficient to be small. This first restricts W to a constant multiple
of b, then forces that coefficient to vanish.
-/

namespace Erdos699.Peaks.Eight.Twist
open Krawtchouk Slots Finset
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 1000000000

private theorem cost {x n b c e k : ℕ}
    (hn : x^100000000 ≤ n) (hc : c ≤ x^400) (hb : b^1000000 ≤ n^e) :
    (c * b^k)^1000000 ≤ n^(4 + e*k) := by
  rw [mul_pow, ← pow_mul b, Nat.mul_comm k, pow_mul b, pow_add, pow_mul n e k]
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left hb _)
  refine (Nat.pow_le_pow_left hc _).trans (le_trans ?_ (Nat.pow_le_pow_left hn 4))
  rw [← pow_mul, ← pow_mul]

theorem small_scale {n b W : ℕ} (hn : 2^100000000 ≤ n) (hn' : 1 < n)
    (hb : n^133980 ≤ b^1000000)
    (hq : (b^2*W)^1000000 ≤ n^690630) : 2^25*W^2 ≤ n := by
  have hw : W^1000000 ≤ n^422670 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.zero_lt_of_lt hn') 267960)
    rw [← pow_add,show 267960 = 133980*2 by decide,pow_mul]
    rw [mul_pow,← pow_mul, Nat.mul_comm 2, pow_mul] at hq
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 2)).trans hq
  apply le_of_not_gt
  intro h
  exact (Nat.pow_lt_pow_left h (by decide : 1000000 ≠ 0)).not_ge
    ((cost (k:=2) hn (by decide +kernel : 2^25 ≤ 2^400) hw).trans
      (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn') (by decide)))

private theorem no_large {n b W : ℕ} (hn : 2^100000000 ≤ n) (hn' : 1 < n)
    (hb : b ≤ W) (hq : (b^2*W)^1000000 ≤ n^690630) (h : n ≤ 2^101*b^4) : False := by
  have hh : n^3 ≤ 2^303*(b^2*W)^4 := by
    refine (Nat.pow_le_pow_left h 3).trans ?_
    rw [mul_pow,← pow_mul,← pow_mul,show 4*3 = 3*4 by decide,pow_mul b 3]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by rw [pow_succ b 2]; exact Nat.mul_le_mul_left _ hb) _)
  have hl := Nat.pow_le_pow_left hh 1000000
  rw [← pow_mul] at hl
  have hu := cost (k:=4) hn (by decide +kernel : 2^303 ≤ 2^400) hq
  exact (Nat.pow_lt_pow_right hn' (by decide : 4 + 690630*4 < 3*1000000)).not_ge (hl.trans hu)

private theorem arch {A B C : ℤ} {n b W : ℕ}
    (ha : A.natAbs ≤ W) (hb : B.natAbs ≤ b) (hc : C.natAbs ≤ b^2)
    (hw : b ≤ W) (hU : W^2 ≤ n*C.natAbs) :
    (H A B C n).natAbs ≤ 2^26 * (b^2*W)^3 * n^3 := by
  let U := n*C.natAbs
  have h1 := (cubic_bound ha hb hc hw).1
  have h2 := tail (n:=n) ha (hb.trans hw) (hc.trans (Nat.pow_le_pow_left hw 2)) hU
  have h3 := Int.natAbs_add_le (H A B C n - ((n:ℤ)*C)^3*E A B C)
    (((n:ℤ)*C)^3*E A B C)
  rw [sub_add_cancel, Int.natAbs_mul (((n:ℤ)*C)^3), Int.natAbs_pow,
    Int.natAbs_mul, Int.natAbs_natCast] at h3
  refine h3.trans ((Nat.add_le_add h2 (Nat.mul_le_mul_left _ h1)).trans ?_)
  have h4 : 2^25*U^2*W^5 ≤ 2^25*U^3*W^3 := by
    convert Nat.mul_le_mul_left (2^25*U^2*W^3) hU using 1
    all_goals unfold U
    all_goals ring
  refine (Nat.add_le_add h4 le_rfl).trans ?_
  have h5 : U ≤ n*b^2 := Nat.mul_le_mul_left _ hc
  convert Nat.mul_le_mul (Nat.mul_le_mul (by decide : 2^25 + 2^16 ≤ 2^26)
    (Nat.pow_le_pow_left h5 3)) (le_refl (W^3)) using 1
  all_goals try unfold U
  all_goals ring

theorem cubic_zero {A B C : ℤ} {n b : ℕ} (hn : 2^100000000 ≤ n)
    (hn' : 1 < n) (hb0 : 0 < b) (hb : B.natAbs ≤ b) (hc : C.natAbs ≤ b^2)
    (hc' : b ≤ 2*C.natAbs)
    (hW : 2^25*(max b A.natAbs)^2 ≤ n)
    (hq : (b^2*max b A.natAbs)^1000000 ≤ n^690630) (hH : H A B C n = 0) :
    E A B C = 0 := by
  let W := max b A.natAbs
  let U := n*C.natAbs
  have hw : b ≤ W := le_max_left _ _
  have ha : A.natAbs ≤ W := le_max_right _ _
  have hu : n ≤ U := Nat.le_mul_of_pos_right _ (by clear hn; omega)
  have hW' := hW.trans hu
  have hwp := hb0.trans_le hw
  have hup := (Nat.zero_lt_of_lt hn').trans_le hu
  have hU : W^2 ≤ U := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^25)).trans hW'
  have ht := tail (n:=n) ha (hb.trans hw) (hc.trans (Nat.pow_le_pow_left hw 2)) hU
  rw [hH,zero_sub,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_mul,
    Int.natAbs_natCast] at ht
  have he : U*(E A B C).natAbs ≤ 2^25*W^5 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hup 2)
    convert ht using 1
    all_goals unfold U
    all_goals ring
  have he' : (E A B C).natAbs ≤ W^3 := by
    apply Nat.le_of_mul_le_mul_left _ hup
    refine he.trans ?_
    convert Nat.mul_le_mul_right (W^3) hW' using 1
    unfold W
    ring
  have hw' : W ≤ 2^15*b := by
    have he1 := (cubic_bound ha hb hc hw).2.trans (Nat.add_le_add_right he' _)
    rcases le_total A.natAbs b with h|h
    · rw [show W = b from max_eq_left h]
      exact Nat.le_mul_of_pos_left _ (by decide)
    · have hW0 : A.natAbs = W := (max_eq_right h).symm
      rw [hW0] at he1
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hwp 2)
      rw [← pow_succ' W 2]
      change W^3 ≤ 2^15*b*W^2
      clear hn
      omega
  by_contra hne
  have hen := Int.natAbs_pos.mpr hne
  have he2 := (Nat.le_mul_of_pos_right U hen).trans he
  have he3 : n*b ≤ 2^101*b^4*b := by
    refine (Nat.mul_le_mul_left n hc').trans ?_
    have h4 := Nat.mul_le_mul_left 2 (he2.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw' 5)))
    convert h4 using 1
    all_goals try unfold U
    all_goals ring
  exact no_large hn hn' hw hq (Nat.le_of_mul_le_mul_right he3 hb0)


private theorem cover {n j : ℕ} (hj : j ≤ n) (x y : ℤ) :
    Covers j (n-j) (H (x*j+y*(n-j:ℕ)) (x+y) (x*y) n).natAbs (fun _ => 1) := by
  have hN : (j:ℤ) + ((n-j:ℕ):ℤ) = n := by omega
  have hh (q s t l : ℕ) (hl : s+t < l) (hs : s ≡ j [MOD q]) (ht : t ≡ n-j [MOD q]) :
      (q:ℤ) ∣ seq (x*j+y*(n-j:ℕ)) (x+y) (x*y) n l := by
    have h := residue_dvd x y hl hs ht
    rw [K,hN] at h
    exact Int.natAbs_dvd_natAbs.mp h
  intro s t q hst hs ht
  rw [pow_one]
  suffices hh' : (q:ℤ) ∣ H (x*j+y*(n-j:ℕ)) (x+y) (x*y) n by
    exact Int.natAbs_dvd_natAbs.mpr hh'
  unfold H
  apply dvd_sub (dvd_mul_of_dvd_right (hh q s t 8 hst hs ht) _)
  by_cases h7 : s+t < 7
  · exact dvd_mul_of_dvd_right (hh q s t 7 h7 hs ht) _
  have he := hs.add ht
  rw [show s+t = 7 by omega,Nat.add_sub_of_le hj] at he
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr he)) _) _

private theorem lower {n j F : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hpos : 0 < F) (hv : Covers j (n-j) F (fun _ => 1)) :
    n^8 ≤ 840^8 * F * ∏ p ∈ indices 8, top n 8 p := by
  choose pos hp hd using fun p => locate (by decide : 1 ≤ 8) n p
  have ha := prime_bound hij hj hbad hpos hv 11 (pos 11)
    (by decide) (by decide) (hp 11) (hd 11)
  have hm : ∑ _ ∈ range 8, (1:ℕ) = 8 := by decide +kernel
  have h := weighted (M:=8) (D:=0) (E:=8) (C:=F) hij hj hp hd hbad ha hm
    (Nat.add_zero _) hpos (by simp) hv
  rw [show (indices 8).filter (· ≠ 11) = indices 8 by decide +kernel] at h
  simpa only [pow_one] using h

private theorem numeric {n F T Q : ℕ} (hn : 2^100000000 ≤ n) (hn' : 1 < n)
    (hlo : n^8 ≤ 840^8*F*T)
    (ht : T^1000000 ≤ n^2928088) (hq : Q^1000000 ≤ n^690630)
    (hf : F ≤ 2^26 * Q^3 * n^3) : False := by
  have h1 : n^8 ≤ (840^8*2^26*Q^3)*n^3*T := by
    refine hlo.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf)).trans_eq ?_)
    ring
  have h2 := Nat.pow_le_pow_left h1 1000000
  rw [← pow_mul, mul_pow, mul_pow,← pow_mul n 3] at h2
  have h3 := cost (k:=3) hn (by decide +kernel : 840^8*2^26 ≤ 2^400) hq
  have h4 := h2.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ h3) ht)
  rw [← pow_add,← pow_add] at h4
  exact (Nat.pow_lt_pow_right hn' (by decide : 4+690630*3+3*1000000+2928088 < 8*1000000)).not_ge h4

theorem forced {n j b W : ℕ} {x y : ℤ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ha : (x*j+y*(n-j:ℕ)).natAbs ≤ W) (hb : (x+y).natAbs ≤ b) (hc : (x*y).natAbs ≤ b^2)
    (hw : b ≤ W) (hU : W^2 ≤ n*(x*y).natAbs)
    (hq : (b^2*W)^1000000 ≤ n^690630) :
    H (x*j+y*(n-j:ℕ)) (x+y) (x*y) n = 0 := by
  by_contra hh
  exact numeric (large hij hj hbad) (by omega)
    (lower hij hj hbad (Int.natAbs_pos.mpr hh) (cover (by omega) x y))
    (Krawtchouk.peak_total (large hij hj hbad) (by omega)) hq (arch ha hb hc hw hU)

end Erdos699.Peaks.Eight.Twist

/-!
# An asymmetric strip around all rational slopes in column eight
-/

namespace Erdos699.Peaks.Eight
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1000000000

private theorem twist_primitive {n j a b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hb : 0 < b) (ha : a ≤ b) (hc : a.Coprime b)
    (hcost : (b^2 * max b (Nat.dist (b*j) (a*n)))^1000000 ≤ n^690630)
    (hdis : Nat.dist (b*j) (a*n) ^ 1000000 ≤ n^633980) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_cases hlow : b^1000000 ≤ n^133980
  · exact rational_strip_sharp hij hj hb ha hlow hdis
  by_contra hbad
  have hsmall : ¬b ≤ 2^128 := by
    intro h
    exact hbad (rational_strip hij hj hb ha
      (Krawtchouk.small_den (by decide) (large hij hj hbad) (by omega) h) hdis)
  have ha' : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega] at hc
    have h1 : b = 1 := by simpa using hc.gcd_eq_one
    exact hsmall (h1.le.trans (by decide))
  have hab : a < b := by
    by_contra! h
    rw [show a = b by omega] at hc
    have h1 : b = 1 := by simpa using hc.gcd_eq_one
    exact hsmall (h1.le.trans (by decide))
  let x := (b:ℤ)-a
  let y := -(a:ℤ)
  let A := x*j+y*(n-j:ℕ)
  let W := max b A.natAbs
  have he : A = (b:ℤ)*j - (a:ℤ)*n := by
    unfold A x y
    rw [Nat.cast_sub (by omega : j ≤ n)]
    ring
  have hd : A.natAbs = Nat.dist (b*j) (a*n) := by
    rw [he,← Nat.cast_mul,← Nat.cast_mul,Nat.dist_eq_max_sub_min]
    omega
  have hq : (b^2*W)^1000000 ≤ n^690630 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (max_le_max le_rfl hd.le)) _).trans hcost
  have hn' : 1 < n := by omega
  have hB : (x+y).natAbs ≤ b := by unfold x y; omega
  have hC : (x*y).natAbs ≤ b^2 := by
    rw [Int.natAbs_mul,pow_two]
    unfold x y
    exact Nat.mul_le_mul (by omega) (by omega)
  have hC' : b ≤ 2*(x*y).natAbs := by
    have hl : 0 < x.natAbs := by unfold x; omega
    have hr : 0 < y.natAbs := by unfold y; omega
    have heq : b = x.natAbs + y.natAbs := by unfold x y; omega
    rw [Int.natAbs_mul,heq]
    exact (Nat.add_le_add (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hl)).trans_eq (two_mul _).symm
  have hU : n ≤ n*(x*y).natAbs := Nat.le_mul_of_pos_right _ (by omega)
  have hW := Twist.small_scale (large hij hj hbad) hn' (le_of_not_ge hlow) hq
  have hu : W^2 ≤ n*(x*y).natAbs :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^25)).trans (hW.trans hU)
  have hH := Twist.forced hij hj hbad (le_max_right b _) hB hC (le_max_left _ _) hu hq
  have hE := Twist.cubic_zero (large hij hj hbad) hn' hb hB hC hC' hW hq hH
  exact hsmall (Twist.small hc he (by unfold x y; ring) rfl hH hE)

theorem rational_strip_twist {n j a b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hb : 0 < b) (ha : a ≤ b)
    (hcost : (b^2 * max b (Nat.dist (b*j) (a*n)))^1000000 ≤ n^690630)
    (hdis : Nat.dist (b*j) (a*n) ^ 1000000 ≤ n^633980) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hb
  have hb' : (b/g)*g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have ha' : (a/g)*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hu : Nat.dist (b/g*j) (a/g*n) * g = Nat.dist (b*j) (a*n) := by
    rw [← Nat.dist_mul_right, Nat.mul_right_comm (b/g) j g, Nat.mul_right_comm (a/g) n g,
      hb', ha']
  have hw := (Nat.le_mul_of_pos_right _ hg).trans_eq hu
  have h1 := Nat.div_le_self b g
  have h2 := Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) (max_le_max h1 hw)
  refine twist_primitive (a:=a/g) (b:=b/g) hij hj ?_ (Nat.div_le_div_right ha)
    (Nat.coprime_div_gcd_div_gcd hg) ((Nat.pow_le_pow_left h2 _).trans hcost)
    ((Nat.pow_le_pow_left hw _).trans hdis)
  exact Nat.pos_of_mul_pos_right (hb'.symm ▸ hb)

end Erdos699.Peaks.Eight
