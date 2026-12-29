module

public import Erdos699.EightSoloGridDoubleRow
public import Erdos699.EightTwistGrid
import Mathlib.Tactic.Ring

/-!
# The cubic term at a triple point on a free row

The row always has a second large mark. At the triple point this makes
the pure cubic coefficient in Y nonzero. The degree-three part of the
translation therefore cannot vanish at the candidate. It is, however,
divisible there by the fourth power of the grid gcd.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Quartic025 JointForm.SoloGrid.Contact

set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000

variable {n j t s : ℕ}

theorem other_free_mark (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ)) (s : ℕ) :
    ∃ u ∈ largeMarks n j t, u ≠ s := by
  by_contra! h
  have hle : (largeMarks n j t).card ≤ 1 := by
    have hs : largeMarks n j t ⊆ {s} := fun u hu => mem_singleton.mpr (h u hu)
    exact (card_le_card hs).trans (card_singleton _).le
  obtain ⟨v,_,hv,_,hl⟩ := heavy_point_one hij hj hbad hr ht hle
  have hu := slot_gcd_lt hij hj hbad (t:=t) (by simp at ht; omega) hv
  exact hu.not_ge ((Nat.pow_le_pow_right (by omega : 0 < n)
    (by decide : 769800 ≤ 999997)).trans hl)

private def cubic (R : Poly) : Poly :=
  ⟨0,0,R.q,0,R.s,0,0,R.w,0,0,0,R.b,0,0,0⟩

private theorem cubic_val (R : Poly) (X Y : ℤ) :
    (cubic R).val X Y = R.q*Y^3 + R.s*X*Y^2 + R.w*X^2*Y + R.b*X^3 := by
  simp [Poly.val,cubic]

private theorem cubic_bound {R : Poly} (hv : ∀ i, (R.vector i).natAbs ≤ 2^200)
    {X Y : ℤ} {L : ℕ} (hx : X.natAbs ≤ L) (hy : Y.natAbs ≤ L) :
    ((cubic R).val X Y).natAbs ≤ 2^202 * L^3 := by
  have hq : R.q.natAbs ≤ 2^200 := hv 2
  have hs : R.s.natAbs ≤ 2^200 := hv 4
  have hw : R.w.natAbs ≤ 2^200 := hv 7
  have hb : R.b.natAbs ≤ 2^200 := hv 11
  have h1 : (R.q*Y^3).natAbs ≤ 2^200*L^3 := by
    rw [Int.natAbs_mul,Int.natAbs_pow]
    exact Nat.mul_le_mul hq (Nat.pow_le_pow_left hy _)
  have h2 : (R.s*X*Y^2).natAbs ≤ 2^200*L^3 := by
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hs hx) (Nat.pow_le_pow_left hy 2)).trans_eq (by ring)
  have h3 : (R.w*X^2*Y).natAbs ≤ 2^200*L^3 := by
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hw (Nat.pow_le_pow_left hx 2)) hy).trans_eq (by ring)
  have h4 : (R.b*X^3).natAbs ≤ 2^200*L^3 := by
    rw [Int.natAbs_mul,Int.natAbs_pow]
    exact Nat.mul_le_mul hb (Nat.pow_le_pow_left hx _)
  rw [cubic_val]
  refine (Int.natAbs_add_le _ _).trans ?_
  refine (Nat.add_le_add (Int.natAbs_add_le _ _) h4).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add (Int.natAbs_add_le _ _) h3) _).trans ?_
  exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h1 h2) _) _).trans_eq (by ring)

private theorem cubic_dvd {R : Poly} (he : R.e = 0) (hd : R.d = 0) (hy : R.y = 0)
    (hc : R.c = 0) (hx : R.x = 0) (hu : R.u = 0)
    {X Y q : ℤ} (hX : q ∣ X) (hY : q ∣ Y) (hp : R.val X Y = 0) :
    q^4 ∣ (cubic R).val X Y := by
  obtain ⟨a,rfl⟩ := hX
  obtain ⟨b,rfl⟩ := hY
  refine ⟨-(R.k*b^4+R.p*a*b^3+R.r*a^2*b^2+R.v*a^3*b+R.a*a^4),?_⟩
  rw [cubic_val]
  apply sub_eq_zero.mp
  convert hp using 1
  unfold Poly.val
  rw [he,hd,hy,hc,hx,hu]
  ring

private theorem constant_zero (P : Poly) (h0 : P.val t s = 0) :
    (translate P t s).e = 0 := by
  have hh := translate_val P t s 0 0
  rw [zero_add,zero_add,h0] at hh
  simpa [Poly.val] using hh

theorem triple_cubic_ne (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : SmallCurve P n j)
    (ht : t ∈ ({3,4,6,7} : Finset ℕ)) (htr : TriplePoint P t s) :
    (translate P t s).q ≠ 0 := by
  obtain ⟨u,hu,hne⟩ := other_free_mark hij hj hbad hr ht s
  have ht' : t < 8 := by simp at ht; omega
  have h0 := hc.2.2.2 t ht' u hu
  let R := translate P t s
  have h1 : R.val 0 ((u:ℤ)-s) = 0 := by
    rw [translate_val,zero_add,sub_add_cancel,h0]
  have he : R.e = 0 := constant_zero P htr.1.1
  have hY : R.y = 0 := htr.1.2.2
  have hU : R.u = 0 := htr.2.2.2
  have hK : R.k ≠ 0 := hc.1
  intro hq
  change R.q = 0 at hq
  simp only [Poly.val,he,hY,hU,hq,mul_zero,zero_mul,add_zero,
    zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0)] at h1
  exact mul_ne_zero hK (pow_ne_zero 4 (by omega : (u:ℤ)-s ≠ 0)) h1

theorem triple_bound (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : SmallCurve P n j)
    (ht : t ∈ ({3,4,6,7} : Finset ℕ)) (hs : s ≤ t) (htr : TriplePoint P t s) :
    (Nat.gcd (n-t) (j-s))^4 ≤ 2^202*n^3 := by
  have ht' : t < 8 := by simp at ht; omega
  let R := translate P t s
  let Q := translate (cubic R) (-(t:ℤ)) (-(s:ℤ))
  have hv : ∀ i, (R.vector i).natAbs ≤ 2^200 := by
    apply Poly.vector_bound
    intro x hx y hy
    rw [translate_val,← Nat.cast_add,← Nat.cast_add]
    exact hc.2.1 _ (by omega) _ (by omega)
  have he : R.e = 0 := constant_zero P htr.1.1
  have hq : R.q ≠ 0 := triple_cubic_ne P hij hj hbad hr hc ht htr
  have hne : ∃ X Y : ℤ, Q.val X Y ≠ 0 := by
    refine ⟨t,(s:ℤ)+1,?_⟩
    rw [translate_val,add_neg_cancel,show (s:ℤ)+1 + -(s:ℤ) = 1 by ring,cubic_val]
    simpa using hq
  have hz : Q.val n j ≠ 0 := by
    apply Q.no_zero_above hij hj hbad hr (four_large hij hj hbad hr) hne rfl
      (b:=211) (by decide)
    intro u hu v hv'
    rw [translate_val]
    exact (cubic_bound hv (L:=8) (by omega) (by omega)).trans (by decide +kernel)
  let q := Nat.gcd (n-t) (j-s)
  have hd : (q:ℤ)^4 ∣ Q.val n j := by
    rw [translate_val,← sub_eq_add_neg,← sub_eq_add_neg]
    apply cubic_dvd he htr.1.2.1 htr.1.2.2 htr.2.1 htr.2.2.1 htr.2.2.2
    · rw [← Nat.cast_sub (by omega : t ≤ n)]
      exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    · rw [← Nat.cast_sub (by omega : s ≤ j)]
      exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    rw [translate_val,sub_add_cancel,sub_add_cancel,hc.2.2.1]
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_pow,Int.natAbs_natCast] at hd'
  apply (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd').trans
  rw [translate_val]
  exact cubic_bound hv (by omega) (by omega)

private theorem triple_arithmetic {a d : ℕ} (ha : 1 < a) (hn : a^100000000 ≤ n)
    (hd : d^4 ≤ a^202*n^3) : d^1000000 < n^750001 := by
  have hn' : 0 < n := (pow_pos (by omega : 0 < a) _).trans_le hn
  have hs : (a^202)^250000 < n := by
    rw [← pow_mul]
    exact (Nat.pow_lt_pow_right ha (by decide : 202*250000 < 100000000)).trans_le hn
  rw [show 1000000 = 4*250000 by decide,pow_mul]
  apply (Nat.pow_le_pow_left hd 250000).trans_lt
  rw [mul_pow,← pow_mul n,show 3*250000 = 750000 by decide,pow_succ' n 750000]
  exact Nat.mul_lt_mul_of_pos_right hs (pow_pos hn' _)

/-- The cubic argument also improves the bound on every large free mark:
a hypothetical violation would first force a triple point. -/
theorem free_mark_power (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : SmallCurve P n j)
    (ht : t ∈ ({3,4,6,7} : Finset ℕ)) (hs : s ∈ largeMarks n j t) :
    (Nat.gcd (n-t) (j-s))^1000000 < n^750001 := by
  have ht' : t < 8 := by simp at ht; omega
  have hs' := mark_le hij hj hbad ht' (mem_filter.mp hs).1
  by_contra! h
  have htr := triple_at P hij hj hbad hr hc ht' hs
    ((Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 571458 ≤ 750001)).trans h)
  exact h.not_gt (triple_arithmetic (by decide : 1 < 2) (large hij hj hbad)
    (triple_bound P hij hj hbad hr hc ht hs' htr))

end Erdos699.Peaks.Eight.Solo
