module

public import Erdos699.EightKrawtchouk
public import Erdos699.EightEarlySharper
public import Erdos699.EightForcing

/-!
# Growth and nonvanishing of the first eight moments
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Krawtchouk

set_option maxHeartbeats 1300000

private theorem step_size {A B C : ℤ} {n b t : ℕ}
    (hn : 8 ≤ n) (hb : B.natAbs ≤ b) (hc : C.natAbs ≤ b^2) (ht : t < 7) :
    let f := fun i => (seq A B C n i).natAbs
    f (t+2) ≤ (A.natAbs + 7*b) * f (t+1) + 7*(n*b^2)*f t ∧
    A.natAbs*f (t+1) ≤ f (t+2) + 7*b*f (t+1) + 7*(n*b^2)*f t := by
  let S := seq A B C n
  let u := B*((t:ℤ)+1)*S (t+1)
  let v := C*((t:ℤ)+1)*((n:ℤ)-t)*S t
  have hs : ((t:ℤ)+1).natAbs ≤ 7 := by omega
  have hu : u.natAbs ≤ 7*b*(S (t+1)).natAbs := by
    unfold u
    rw [Int.natAbs_mul, Int.natAbs_mul, Nat.mul_comm 7 b]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hb hs)
  have hv : v.natAbs ≤ 7*(n*b^2)*(S t).natAbs := by
    unfold v
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
      show 7*(n*b^2) = b^2*7*n by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hc hs) (by omega))
  have he : S (t+2) = A*S (t+1) - u + v := by
    unfold S u v
    rw [recur]
    ring
  constructor
  · change (S (t+2)).natAbs ≤ _
    rw [he, Nat.add_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
      ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (Int.natAbs_mul _ _).le hu)) hv)
  · have hh : A*S (t+1) = S (t+2) + u - v := by rw [he]; ring
    change A.natAbs * (S (t+1)).natAbs ≤ _
    rw [← Int.natAbs_mul, hh]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add
      ((Int.natAbs_add_le _ _).trans (Nat.add_le_add le_rfl hu)) hv)

private theorem sum_sq (x y : ℕ) : (x+y)^2 ≤ 2*x^2+2*y^2 := by
  have h : ((x:ℤ)+y)^2 ≤ 2*(x:ℤ)^2+2*(y:ℤ)^2 := by
    nlinarith only [sq_nonneg ((x:ℤ)-y)]
  exact_mod_cast h

private theorem arithmetic {r d b q s t u : ℕ} (hd : d^2 ≤ r) (hb : b^2 ≤ r) (hq : q ≤ r)
    (hs : s^2 ≤ (256*r)^u) (ht : t^2 ≤ (256*r)^(u+1)) :
    ((d+7*b)*t+7*q*s)^2 ≤ (256*r)^(u+2) := by
  have he : (d+7*b)^2 ≤ 100*r := by
    refine (sum_sq _ _).trans ?_
    rw [mul_pow]
    omega
  refine (sum_sq _ _).trans ?_
  rw [mul_pow (d+7*b), mul_pow (7*q), mul_pow 7]
  refine (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul he ht))
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 2)) hs))).trans ?_
  rw [pow_succ _ (u+1), pow_succ _ u]
  have hi : 51298 ≤ (65536:ℕ) := by decide
  convert Nat.mul_le_mul_right ((256*r)^u*r^2) hi using 1 <;> ring

theorem upper {A B C : ℤ} {n b r : ℕ} (hn : 8 ≤ n) (hb : B.natAbs ≤ b)
    (hc : C.natAbs ≤ b^2) (ha : A.natAbs^2 ≤ r) (hr : n*b^2 ≤ r)
    (l : ℕ) (hl : l ≤ 8) : (seq A B C n l).natAbs^2 ≤ (256*r)^l := by
  induction l using Nat.twoStepInduction with
  | zero => simp [seq]
  | one => rw [seq, pow_one]; omega
  | more i h0 h1 =>
    have h := (step_size (A:=A) hn hb hc (show i < 7 by omega)).1
    have hb' : b^2 ≤ r := (Nat.le_mul_of_pos_left _ (by omega : 0 < n)).trans hr
    exact (Nat.pow_le_pow_left h 2).trans
      (arithmetic ha hb' hr (h0 (by omega)) (h1 (by omega)))

private theorem push {d b n s t u : ℕ}
    (hd : 1024*(n*b^2) < d^2) (hn : 1 ≤ n)
    (hs : d*s ≤ 2*t) (ht : d*t ≤ u+7*b*t+7*(n*b^2)*s) : d*t ≤ 2*u := by
  have hd0 : 0 < d := by by_contra! h; rw [show d = 0 by omega] at hd; simp at hd
  have hb : 28*b ≤ d := by
    by_contra! h
    have hz := Nat.pow_le_pow_left h.le 2
    rw [mul_pow] at hz
    have := Nat.le_mul_of_pos_left (b^2) hn
    omega
  have h1 : 4*(7*b*t*d) ≤ d^2*t := by
    convert Nat.mul_le_mul_right (t*d) hb using 1 <;> ring
  have h2 : 4*(7*(n*b^2)*s*d) ≤ d^2*t := by
    calc
      _ = 28*(n*b^2)*(d*s) := by ring
      _ ≤ 28*(n*b^2)*(2*t) := Nat.mul_le_mul_left _ hs
      _ = 56*(n*b^2)*t := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have h3 := Nat.mul_le_mul_right d ht
  rw [Nat.add_mul, Nat.add_mul, show d*t*d = d^2*t by ring] at h3
  apply Nat.le_of_mul_le_mul_right _ hd0
  rw [show d*t*d = d^2*t by ring, Nat.mul_assoc]
  omega

theorem away {A B C : ℤ} {n b : ℕ} (hn : 8 ≤ n) (hb : B.natAbs ≤ b)
    (hc : C.natAbs ≤ b^2) (ha : 1024*(n*b^2) < A.natAbs^2) :
    seq A B C n 8 ≠ 0 := by
  have hp : 0 < A.natAbs := by
    by_contra! h
    rw [show A.natAbs = 0 by omega] at ha
    simp at ha
  have h (i : ℕ) (hi : i < 8) :
      A.natAbs * (seq A B C n i).natAbs ≤ 2*(seq A B C n (i+1)).natAbs ∧
      0 < (seq A B C n (i+1)).natAbs := by
    induction i with
    | zero => simp [seq]; omega
    | succ i ih =>
      obtain ⟨h1,h2⟩ := ih (by omega)
      have h3 := push ha (by omega) h1 ((step_size hn hb hc (by omega : i < 7)).2)
      exact ⟨h3, Nat.pos_of_mul_pos_left ((Nat.mul_pos hp h2).trans_le h3)⟩
  exact Int.natAbs_pos.mp (h 7 (by decide)).2

end Erdos699.Peaks.Eight.Krawtchouk

/-!
# Small moments on the residue triangle have to vanish
-/

namespace Erdos699.Peaks.Eight.Krawtchouk
open Slots Finset Nine

set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1000000000

private def exponent (l t : ℕ) := if t < l then 1 else 0

private theorem moment_lower {n j l : ℕ} {x y : ℤ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hl : l = 7 ∨ l = 8) (hf : K x y j (n-j) l ≠ 0) :
    n^l ≤ 840^l * (K x y j (n-j) l).natAbs * ∏ p ∈ indices 8, top n 8 p := by
  let F := (K x y j (n-j) l).natAbs
  have hpos : 0 < F := Int.natAbs_pos.mpr hf
  have hv : Covers j (n-j) F (exponent l) := by
    intro s t q _ hs ht
    unfold exponent
    split
    · rw [pow_one]
      exact residue_dvd x y (by assumption) hs ht
    · rw [pow_zero]; exact one_dvd _
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 8) n p
  have ha := prime_bound hij hj hbad hpos hv 11 (pos 11)
    (by decide) (by decide) (ht 11) (hd 11)
  have hm : ∑ s ∈ range 8, exponent l s = l := by
    rcases hl with rfl|rfl <;> decide +kernel
  have h := weighted (M:=l) (D:=0) (E:=l) (C:=F) hij hj ht hd hbad ha hm
    (Nat.add_zero _) hpos (by simp) hv
  rw [show (indices 8).filter (· ≠ 11) = indices 8 by decide +kernel] at h
  refine h.trans (Nat.mul_le_mul_left _ (prod_le_prod fun p hp => ?_))
  have h1 : 0 < top n 8 p := pow_pos (mem_filter.mp hp).2.pos _
  unfold exponent
  split
  · rw [pow_one]
  · rw [pow_zero]; exact h1

private theorem peak_total {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    (∏ p ∈ indices 8, top n 8 p)^1000000 ≤ n^2928088 := by
  have hs := sum_sharp_eight hn hn14
  clear hn
  let L := Nine.low 8 1000000 n
  have hlt (p : ℕ) : top n 8 p ^ 1000000 ≤ n^(L p + 1) :=
    (Nat.le_pow_clog (by omega : 1 < n) _).trans
      (Nat.pow_le_pow_right (by omega : 0 < n)
        (show Nine.levelAt 8 1000000 n p ≤ L p+1 by unfold L Nine.low; omega))
  have hu : (∑ p ∈ indices 8, (L p + 1)) ≤ 2928088 := by
    rw [show indices 8 = {2,3,5,7} by decide +kernel]
    simp [L]
    simp only [Quad.sum, Quad.pack] at hs
    omega
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n) hu)
  rw [← prod_pow, ← prod_pow_eq_pow_sum]
  exact prod_le_prod fun p _ => hlt p

private theorem scale {x n l : ℕ} (hx : 0 < x)
    (hnum : 840^2 * (256*1024) ≤ x^38)
    (hn : x^100000000 ≤ n) (hl : l ≤ 8) :
    ((840^2 * (256*1024))^l)^500000 ≤ n^2 := by
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left hnum l) 500000).trans
    (le_trans ?_ (Nat.pow_le_pow_left hn 2))
  rw [← pow_mul, ← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right hx (by omega)

private theorem compare {n l W e F T : ℕ} (hn : 2^100000000 ≤ n) (hn1 : 1 < n)
    (hl : l ≤ 8) (hlo : n^l ≤ 840^l * F * T)
    (ht : T^1000000 ≤ n^2928088)
    (hf : F^2 ≤ (256*(1024*W))^l)
    (hw : W^500000 ≤ n^e) (he : 2 + e*l + 2928088 < l*1000000) : False := by
  have hs := scale (by decide : 0 < 2) (by decide) hn hl
  have h1 : (840^l*F)^2 ≤ ((840^2 * (256*1024))*W)^l := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm l 2, pow_mul, Nat.mul_assoc (840^2),
      Nat.mul_assoc 256, mul_pow (840^2)]
    exact Nat.mul_le_mul_left _ hf
  have h2 : (840^l*F)^1000000 ≤ n^(2+e*l) := by
    rw [show 1000000 = 2*500000 by decide, pow_mul]
    refine (Nat.pow_le_pow_left h1 _).trans ?_
    rw [mul_pow, mul_pow, ← pow_mul W, Nat.mul_comm l 500000,
      pow_mul W, pow_add, pow_mul n e l]
    exact Nat.mul_le_mul hs (Nat.pow_le_pow_left hw _)
  have hh := Nat.pow_le_pow_left hlo 1000000
  rw [← pow_mul, mul_pow] at hh
  exact (Nat.pow_lt_pow_right hn1 he).not_ge
    (hh.trans ((Nat.mul_le_mul h2 ht).trans_eq (pow_add _ _ _).symm))

theorem forced {n j l W e : ℕ} {x y : ℤ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hl : l = 7 ∨ l = 8)
    (hf : (K x y j (n-j) l).natAbs^2 ≤ (256*(1024*W))^l)
    (hw : W^500000 ≤ n^e) (he : 2 + e*l + 2928088 < l*1000000) :
    K x y j (n-j) l = 0 := by
  by_contra h
  exact compare (large hij hj hbad) (by omega) (by omega) (moment_lower hij hj hbad hl h)
    (peak_total (large hij hj hbad) (by omega)) hf hw he

end Erdos699.Peaks.Eight.Krawtchouk

/-!
# A uniform rational strip in column eight

Write D = bj - an. The eighth moment vanishes if D is small enough.
The recurrence then forces D into the range where the seventh moment
also vanishes. Two consecutive zeros are impossible.
-/

namespace Erdos699.Peaks.Eight
open Krawtchouk

set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

private theorem axis_ne {z : ℤ} {l L n : ℕ} (hz : z ≠ 0) (hl : l ≤ L) :
    seq (z*L) z 0 n l ≠ 0 := by
  induction l using Nat.twoStepInduction with
  | zero => simp [seq]
  | one => rw [seq]; exact mul_ne_zero hz (by omega)
  | more l _ ih =>
    rw [recur, zero_mul, zero_mul, zero_mul, add_zero, ← mul_sub]
    exact mul_ne_zero (mul_ne_zero hz (by omega)) (ih (by omega))

private theorem strip_aux {n j b : ℕ} {x y : ℤ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hne : x ≠ 0 ∨ y ≠ 0) (hs : (x+y).natAbs ≤ b) (hp : (x*y).natAbs ≤ b^2)
    (hden : b^1000000 ≤ n^81680)
    (hdis : (x*j+y*(n-j:ℕ)).natAbs^1000000 ≤ n^633980) : False := by
  let A := x*j+y*(n-j:ℕ)
  let W := max (A.natAbs^2) (n*b^2)
  have hn : 8 ≤ n := by omega
  have hN : (j:ℤ)+((n-j:ℕ):ℤ) = n := by omega
  have hw : (n*b^2)^500000 ≤ n^581680 := by
    rw [mul_pow, ← pow_mul, show 2*500000 = 1000000 by decide]
    exact (Nat.mul_le_mul_left _ hden).trans_eq (pow_add n 500000 81680).symm
  have hW : W^500000 ≤ n^633980 := by
    unfold W
    rcases le_total (A.natAbs^2) (n*b^2) with h | h
    · rw [max_eq_right h]
      exact hw.trans (Nat.pow_le_pow_right (by omega) (by decide))
    · rw [max_eq_left h, ← pow_mul]
      exact hdis
  have hu (l : ℕ) (hl : l ≤ 8) {V : ℕ} (h1 : A.natAbs^2 ≤ 1024*V)
      (h2 : n*b^2 ≤ 1024*V) :
      (K x y j (n-j) l).natAbs^2 ≤ (256*(1024*V))^l := by
    rw [K, hN]
    exact upper hn hs hp h1 h2 l hl
  have h8 : K x y j (n-j) 8 = 0 := by
    refine Krawtchouk.forced hij hj hbad (Or.inr rfl) (hu _ (by decide) ?_ ?_) hW (by decide)
    · exact (le_max_left _ _).trans (Nat.le_mul_of_pos_left _ (by decide))
    · exact (le_max_right _ _).trans (Nat.le_mul_of_pos_left _ (by decide))
  rw [K, hN] at h8
  have hnear : A.natAbs^2 ≤ 1024*(n*b^2) :=
    le_of_not_gt fun h => away hn hs hp h h8
  have h7 : K x y j (n-j) 7 = 0 := by
    refine Krawtchouk.forced hij hj hbad (Or.inl rfl) (hu _ (by decide) hnear ?_) hw (by decide)
    exact Nat.le_mul_of_pos_left _ (by decide)
  rw [K, hN] at h7
  by_cases hxy : x*y = 0
  · rcases mul_eq_zero.mp hxy with hx|hy
    · rw [hx, zero_mul, zero_add, zero_add, zero_mul] at h8
      exact axis_ne (L:=n-j) (hne.resolve_left (not_not.mpr hx)) (by omega) h8
    · rw [hy, zero_mul, add_zero, add_zero, mul_zero] at h8
      exact axis_ne (L:=j) (hne.resolve_right (not_not.mpr hy)) (by omega) h8
  exact adjacent _ _ _ _ hxy 7 (by omega) h7 h8

theorem rational_strip {n j a b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hb : 0 < b) (ha : a ≤ b)
    (hden : b^1000000 ≤ n^81680)
    (hdis : Nat.dist (b*j) (a*n) ^ 1000000 ≤ n^633980) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hbad
  refine strip_aux (x:=(b:ℤ)-a) (y:=-(a:ℤ)) hij hj hbad (by omega) (by omega) ?_ hden ?_
  · rw [Int.natAbs_mul, pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  · have he : ((b:ℤ)-a)*j + -(a:ℤ)*((n-j:ℕ):ℤ) = ((b*j:ℕ):ℤ)-((a*n:ℕ):ℤ) := by
      rw [Nat.cast_sub (by omega : j ≤ n), Nat.cast_mul, Nat.cast_mul]
      ring
    rw [he]
    have he' : (((b*j:ℕ):ℤ)-((a*n:ℕ):ℤ)).natAbs = Nat.dist (b*j) (a*n) := by
      rw [Nat.dist_eq_max_sub_min]
      omega
    rwa [he']

end Erdos699.Peaks.Eight
