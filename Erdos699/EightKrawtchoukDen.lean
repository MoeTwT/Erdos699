module

public import Erdos699.EightKrawtchoukSize
import all Erdos699.EightKrawtchoukSize
public import Erdos699.EightForcing
import all Erdos699.EightForcing
import all Erdos699.EightRamp

/-!
# Prime factors of a rational zero of the eighth moment

The mixed finite difference is divisible by the product of the
step sizes even when these have a common prime factor.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Krawtchouk
open Slots Finset
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1000000000

private structure Mixed (u v x y z w : ℤ) : Prop where
  left : y ≡ x [ZMOD u]
  right : w ≡ z [ZMOD u]
  down : z ≡ x [ZMOD v]
  up : w ≡ y [ZMOD v]
  cross : u*v ∣ x-y-z+w

namespace Mixed
variable {u v x y z w a b c d : ℤ}

private theorem const (a : ℤ) : Mixed u v a a a a := by
  refine ⟨.refl _, .refl _, .refl _, .refl _, ?_⟩
  simp

private theorem row (h : y ≡ x [ZMOD u]) : Mixed u v x y x y := by
  refine ⟨h,h,.refl _,.refl _,?_⟩
  rw [show x-y-x+y = 0 by ring]
  exact dvd_zero _

private theorem col (h : z ≡ x [ZMOD v]) : Mixed u v x x z z := by
  refine ⟨.refl _,.refl _,h,h,?_⟩
  simp

private theorem add (h : Mixed u v x y z w) (h' : Mixed u v a b c d) :
    Mixed u v (x+a) (y+b) (z+c) (w+d) := by
  refine ⟨h.left.add h'.left, h.right.add h'.right, h.down.add h'.down, h.up.add h'.up,?_⟩
  convert dvd_add h.cross h'.cross using 1
  ring

private theorem sub (h : Mixed u v x y z w) (h' : Mixed u v a b c d) :
    Mixed u v (x-a) (y-b) (z-c) (w-d) := by
  refine ⟨h.left.sub h'.left, h.right.sub h'.right, h.down.sub h'.down, h.up.sub h'.up,?_⟩
  convert dvd_sub h.cross h'.cross using 1
  ring

private theorem mul (h : Mixed u v x y z w) (h' : Mixed u v a b c d) :
    Mixed u v (x*a) (y*b) (z*c) (w*d) := by
  refine ⟨h.left.mul h'.left, h.right.mul h'.right, h.down.mul h'.down, h.up.mul h'.up,?_⟩
  have h1 := mul_dvd_mul (Int.modEq_iff_dvd.mp h.left) (Int.modEq_iff_dvd.mp h'.up)
  have h2 := mul_dvd_mul (Int.modEq_iff_dvd.mp h'.right) (Int.modEq_iff_dvd.mp h.down)
  convert dvd_add (dvd_add (dvd_mul_of_dvd_right h'.cross x) h1)
    (dvd_add h2 (dvd_mul_of_dvd_left h.cross d)) using 1
  ring

private theorem rec_seq {i j k l r s t g : ℤ}
    (h1 : Mixed u v x y z w) (h2 : Mixed u v a b c d)
    (h3 : Mixed u v i j k l) (h4 : Mixed u v r s t g) (h : ℕ) :
    Mixed u v (seq x a i r h) (seq y b j s h) (seq z c k t h) (seq w d l g h) := by
  induction h using Nat.twoStepInduction with
  | zero => simp only [seq]; exact const _
  | one => simp only [seq]; exact h1
  | more h h0 h1' =>
    simp only [recur]
    exact ((h1.sub (h2.mul (const _))).mul h1').add
      (((h3.mul (const _)).mul (h4.sub (const _))).mul h0)

end Mixed

private theorem double_dvd {j k s t q b : ℕ} {y : ℤ}
    (h : K (b+y) y j k 8 = 0) (hst : s+t < 8) (hs : s ≡ j [MOD q]) (ht : t ≡ k [MOD q]) :
    b*q ∣ (K y y j k 8).natAbs := by
  have hh : Mixed (b:ℤ) q (b+y) y (b+y) y :=
    Mixed.row (Int.modEq_iff_dvd.mpr (by rw [add_sub_cancel_right]))
  have hx := Mixed.col (u:=(b:ℤ)) (Int.natCast_modEq_iff.mpr hs)
  have hy := Mixed.col (u:=(b:ℤ)) (Int.natCast_modEq_iff.mpr ht)
  have hz : Mixed (b:ℤ) q (K (b+y) y j k 8) (K y y j k 8) (K (b+y) y s t 8) (K y y s t 8) :=
    Mixed.rec_seq ((hh.mul hx).add ((Mixed.const y).mul hy)) (hh.add (Mixed.const y))
      (hh.mul (Mixed.const y)) (hx.add hy) _
  have hv := hz.cross
  rw [h, triangle _ _ hst, triangle _ _ hst, zero_sub, sub_zero, add_zero, dvd_neg] at hv
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hv

private theorem equal_step (y n : ℤ) (t : ℕ) :
    seq (y*n) (y+y) (y*y) n (t+1) = y*(n-t)*seq (y*n) (y+y) (y*y) n t := by
  induction t with
  | zero => simp [seq]
  | succ t ih =>
    rw [recur, ih]
    push_cast
    ring

private theorem equal_size (y : ℤ) {n l : ℕ} (hl : l ≤ n) :
    (seq (y*n) (y+y) (y*y) n l).natAbs =
      y.natAbs^l * ∏ i ∈ range l, (n-i) := by
  induction l with
  | zero => simp [seq]
  | succ l ih =>
    rw [equal_step, Int.natAbs_mul, Int.natAbs_mul, ih (by omega),
      show ((n:ℤ)-l).natAbs = n-l by omega, prod_range_succ, pow_succ]
    ring

theorem denominator_support {n j a b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hz : K ((b:ℤ)-a) (-a) j (n-j) 8 = 0) :
    ∀ p : ℕ, p.Prime → p ∣ b → p < 8 := by
  rw [sub_eq_add_neg] at hz
  have he : (K (-a) (-a) j (n-j) 8).natAbs = a^8 * block n (fun _ => 1) := by
    unfold K
    rw [← mul_add, show (j:ℤ)+((n-j:ℕ):ℤ) = n by omega, equal_size _ (by omega)]
    simp [block]
  have hh : ∀ s t q : ℕ, s+t < 8 → s ≡ j [MOD q] → t ≡ n-j [MOD q] →
      b*q ∣ a^8 * block n (fun _ => 1) :=
    fun _ _ _ hst hs ht => he ▸ double_dvd hz hst hs ht
  obtain ⟨F,hF⟩ := show b ∣ a^8 * block n (fun _ => 1) by
    simpa using hh 0 0 1 (by decide) (by simp [Nat.ModEq, Nat.mod_one]) (by simp [Nat.ModEq, Nat.mod_one])
  have hp0 : 0 < block n (fun _ => 1) := block_pos (by omega) _
  have hf := Nat.pos_of_mul_pos_left (hF ▸ Nat.mul_pos (Nat.pow_pos ha) hp0 : 0 < b*F)
  have hv : Covers j (n-j) F (fun _ => 1) := by
    intro s t q hst hs ht
    rw [pow_one]
    apply (Nat.mul_dvd_mul_iff_left hb).mp
    rw [← hF]
    exact hh _ _ _ hst hs ht
  intro p hp hd
  by_contra! hpi
  obtain ⟨t,ht,h⟩ := locate (by decide : 1 ≤ 8) n p
  have hl := prime_bound hij hj hbad hf hv p t hp hpi ht h
  have hu := Eight.peak_cost (m:=fun _ => 1) (M:=8) hp (by omega) ht h (by decide +kernel)
  rw [Nat.log_of_lt (by omega : 7 < p)] at hu
  have hnpa : ¬ p ∣ a := by
    intro hh
    have h1 := Nat.dvd_gcd hh hd
    rw [hc.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hnp8 : ¬ p ∣ a^8 := fun h => hnpa (hp.dvd_of_dvd_pow h)
  have eq := congrArg (fun z : ℕ => z.factorization p) hF
  simp only [Nat.factorization_mul (Nat.pow_pos ha).ne' hp0.ne',
    Nat.factorization_mul hb.ne' hf.ne', add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnp8] at eq
  have hpos := (hp.pow_dvd_iff_le_factorization hb.ne').mp (by simpa using hd : p^1 ∣ b)
  omega

end Erdos699.Peaks.Eight.Krawtchouk

/-!
# A second solution of the moment recurrence

The consecutive determinant carries each factor of the row. At a
large power dividing the denominator, the second solution is a unit
up to the fixed factor 8!.
-/

namespace Erdos699.Peaks.Eight.Krawtchouk
open Slots Finset

set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1000000000

private def comp (A B C N : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | t+2 => (A-B*(t+1))*comp A B C N (t+1) + C*(t+1)*(N-t)*comp A B C N t

private theorem comp_step (A B C N : ℤ) (t : ℕ) :
    comp A B C N (t+2) =
      (A-B*(t+1))*comp A B C N (t+1) + C*(t+1)*(N-t)*comp A B C N t := by
  rw [comp]

private theorem det_dvd (A B C N : ℤ) (l : ℕ) :
    (∏ t ∈ range l, (N-t)) ∣
      seq A B C N (l+1) * comp A B C N l - seq A B C N l * comp A B C N (l+1) := by
  induction l with
  | zero => rw [prod_range_zero]; exact one_dvd _
  | succ l ih =>
    rw [prod_range_succ, recur, comp_step]
    convert dvd_mul_of_dvd_right (mul_dvd_mul ih (dvd_refl (N-(l:ℤ)))) (-(C*(l+1))) using 1
    ring

private theorem comp_congr {u A B C N a b c n : ℤ}
    (hA : A ≡ a [ZMOD u]) (hB : B ≡ b [ZMOD u])
    (hC : C ≡ c [ZMOD u]) (hN : N ≡ n [ZMOD u]) (t : ℕ) :
    comp A B C N t ≡ comp a b c n t [ZMOD u] := by
  induction t using Nat.twoStepInduction with
  | zero => simp only [comp]; exact .refl _
  | one => simp only [comp]; exact .refl _
  | more t h0 h1 =>
    rw [comp_step,comp_step]
    exact ((hA.sub (hB.mul_right _)).mul h1).add
      (((hC.mul_right _).mul (hN.sub (.refl _))).mul h0)

private theorem comp_scale (a A B C N : ℤ) (l : ℕ) :
    comp (a*A) (a*B) (a^2*C) N (l+1) = a^l * comp A B C N (l+1) := by
  induction l using Nat.twoStepInduction with
  | zero => simp [comp]
  | one => simp only [comp]; push_cast; ring
  | more l h0 h1 =>
    rw [comp_step _ _ _ _ (l+1), h0, h1, comp_step A B C N (l+1), pow_succ _ (l+1),
      pow_succ _ l]
    ring

private theorem special {t : ℕ} (ht : t < 7) (a : ℤ) :
    ((t:ℤ)+1)*comp (a*(-(t:ℤ))) (a*(-2)) (a^2*1) t 8 = 40320*a^7 := by
  have h : ∀ r : Fin 7, ((r.val:ℤ)+1) * comp (-(r.val:ℤ)) (-2) 1 r.val 8 = 40320 :=
    by decide +kernel
  rw [comp_scale a _ _ _ _ 7, mul_left_comm, show ((t:ℤ)+1) *
    comp (-(t:ℤ)) (-2) 1 t 8 = 40320 from h ⟨t,ht⟩, mul_comm]

private theorem avoid {p n t j a b : ℕ} (hp : p.Prime) (ht : t < 7)
    (hcop : ¬ p ∣ a) (hb : p^16 ∣ b) (hn : (t:ℤ) ≡ n [ZMOD ((p^16:ℕ):ℤ)])
    (hj : j ≤ n) :
    ¬ p^16 ∣ (comp (((b:ℤ)-a)*j+(-a:ℤ)*((n-j:ℕ):ℤ)) ((b:ℤ)-a + -a)
      (((b:ℤ)-a)*(-a)) n 8).natAbs := by
  let q := ((p^16:ℕ):ℤ)
  have hz : (b:ℤ) ≡ 0 [ZMOD q] := Int.modEq_zero_iff_dvd.mpr (by unfold q; exact_mod_cast hb)
  have hx := hz.sub (Int.ModEq.refl (n:=q) (a:ℤ))
  have hy := Int.ModEq.refl (n:=q) (-(a:ℤ))
  have hA := (hx.mul_right (j:ℤ)).add (hy.mul_right ((n-j:ℕ):ℤ))
  have hB := hx.add hy
  have hC := hx.mul hy
  rw [show (0-(a:ℤ))*j+(-a:ℤ)*((n-j:ℕ):ℤ) = -a*(n:ℤ) by
    rw [Nat.cast_sub hj]; ring] at hA
  rw [show (0-(a:ℤ))+(-a:ℤ) = a*(-2:ℤ) by ring] at hB
  rw [show (0-(a:ℤ))*(-a:ℤ) = (a:ℤ)^2*1 by ring] at hC
  have hA' := hA.trans (hn.symm.mul_left (-(a:ℤ)))
  rw [show -(a:ℤ)*t = a*(-(t:ℤ)) by ring] at hA'
  have hs := (comp_congr hA' hB hC hn.symm 8).mul_left ((t:ℤ)+1)
  rw [special ht] at hs
  intro h
  have hd : q ∣ 40320*(a:ℤ)^7 := hs.dvd_iff.mp
    (dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mp h) _)
  have hd' : p^16 ∣ 40320*a^7 := by unfold q at hd; exact_mod_cast hd
  have hc : Nat.Coprime (a^7) (p^16) := (hp.coprime_pow_of_not_dvd hcop).pow_left _
  have h1 : p^16 ∣ 40320 := hc.symm.dvd_of_dvd_mul_right hd'
  exact (by decide : ¬2^16 ≤ (40320:ℕ)) ((Nat.pow_le_pow_left hp.two_le _).trans
    (Nat.le_of_dvd (by decide) h1))

theorem comp_dvd {n j p t a b : ℕ} (hp : p.Prime) (hj : j ≤ n)
    (hcop : ¬ p ∣ a) (hb : p^16 ∣ b) (ht : t < 7) (hn : top n 8 p ∣ n-t)
    (hn7 : 7 ≤ n)
    (hz : K ((b:ℤ)-a) (-a) j (n-j) 8 = 0) :
    top n 8 p ∣ p^16 * (K ((b:ℤ)-a) (-a) j (n-j) 7).natAbs := by
  let A := ((b:ℤ)-a)*j+(-a:ℤ)*((n-j:ℕ):ℤ)
  let B := (b:ℤ)-a + -a
  let C := ((b:ℤ)-a)*(-a)
  have hN : (j:ℤ)+((n-j:ℕ):ℤ) = n := by omega
  rw [K, hN] at hz ⊢
  change seq A B C n 8 = 0 at hz
  change top n 8 p ∣ p^16 * (seq A B C n 7).natAbs
  by_cases he : depth n 8 p ≤ 16
  · exact dvd_mul_of_dvd_left (pow_dvd_pow p he) _
  have he' : p^16 ∣ n-t := (pow_dvd_pow p (le_of_not_ge he)).trans hn
  have heq : (t:ℤ) ≡ n [ZMOD ((p^16:ℕ):ℤ)] :=
    Int.natCast_modEq_iff.mpr ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr he')
  have hc : ¬ p^16 ∣ (comp A B C n 8).natAbs := avoid hp ht hcop hb heq hj
  have hv : ((top n 8 p):ℤ) ∣ (n:ℤ)-t := by
    rw [← Nat.cast_sub (by omega : t ≤ n)]
    exact_mod_cast hn
  have hh := (hv.trans (dvd_prod_of_mem (fun i : ℕ => (n:ℤ)-i) (mem_range.mpr ht))).trans
    (det_dvd A B C n 7)
  rw [show 7+1 = (8:ℕ) by decide, hz, zero_mul, zero_sub, dvd_neg] at hh
  have hd : top n 8 p ∣ (seq A B C n 7).natAbs * (comp A B C n 8).natAbs := by
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hh
  by_cases h1 : (seq A B C n 7).natAbs = 0
  · rw [h1, mul_zero]; exact dvd_zero _
  have h2 : (comp A B C n 8).natAbs ≠ 0 := fun h => hc (h.symm ▸ dvd_zero _)
  have h3 := (hp.pow_dvd_iff_le_factorization (mul_ne_zero h1 h2)).mp hd
  have h4 : ¬ 16 ≤ (comp A B C n 8).natAbs.factorization p :=
    fun h => hc ((hp.pow_dvd_iff_le_factorization h2).mpr h)
  rw [Nat.factorization_mul h1 h2, add_apply] at h3
  apply (hp.pow_dvd_iff_le_factorization (mul_ne_zero (pow_ne_zero 16 hp.ne_zero) h1)).mpr
  rw [Nat.factorization_mul (pow_ne_zero 16 hp.ne_zero) h1, add_apply,
    Nat.factorization_pow_self hp]
  omega

end Erdos699.Peaks.Eight.Krawtchouk

/-!
# A wider denominator range in the rational strip

A rational zero of the eighth moment must have smooth reduced
denominator. A sufficiently large denominator then supplies a full
peak in the seventh moment up to a constant factor.
-/

namespace Erdos699.Peaks.Eight.Krawtchouk
open Slots Finset

set_option maxHeartbeats 1700000
set_option exponentiation.threshold 1000000000

private theorem small_den {b x n : ℕ} (hx : 0 < x) (hn : x^100000000 ≤ n)
    (hn0 : 0 < n) (hb : b ≤ x^128) : b^1000000 ≤ n^81680 := by
  refine (Nat.pow_le_pow_left hb _).trans ?_
  refine le_trans ?_ ((Nat.pow_le_pow_left hn 2).trans
    (Nat.pow_le_pow_right hn0 (by decide : 2 ≤ 81680)))
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right hx (by decide)

private theorem large_factor {b : ℕ} (hb : 0 < b) (hl : 2^128 < b)
    (hs : ∀ p : ℕ, p.Prime → p ∣ b → p < 8) : ∃ p ∈ indices 8, p^16 ∣ b := by
  by_contra! h
  have hh := Eight.split hb hs
  apply hl.not_ge
  rw [hh]
  refine le_trans ?_ (by decide +kernel : (∏ p ∈ indices 8, p^16) ≤ 2^128)
  apply prod_le_prod
  intro p hp
  have hpr := (mem_filter.mp hp).2
  have hk : ¬16 ≤ b.factorization p := fun he =>
    h p hp ((hpr.pow_dvd_iff_le_factorization hb.ne').mpr he)
  exact Nat.pow_le_pow_right hpr.pos (by omega)

private theorem cost {x n p : ℕ} (hx : 0 < x) (hn : x^100000000 ≤ n)
    (hp : p ≤ x^3) : (p^16)^1000000 ≤ n := by
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left hp 16) 1000000).trans (le_trans ?_ hn)
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right hx (by decide)

private theorem numeric {n W F T : ℕ} (hn : 2^100000000 ≤ n) (hn1 : 1 < n)
    (hlo : n^7 ≤ 840^7 * F * T)
    (ht : T^1000000 ≤ n^2470584)
    (hf : F^2 ≤ (256*(1024*W))^7)
    (hw : W^500000 ≤ n^633980) : False := by
  have hs := scale (by decide : 0 < 2) (by decide) hn (by decide : 7 ≤ 8)
  have h1 : (840^7*F)^2 ≤ ((840^2 * (256*1024))*W)^7 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm 7 2, pow_mul, Nat.mul_assoc (840^2),
      Nat.mul_assoc 256, mul_pow (840^2)]
    exact Nat.mul_le_mul_left _ hf
  have h2 : (840^7*F)^1000000 ≤ n^(2+633980*7) := by
    rw [show 1000000 = 2*500000 by decide, pow_mul]
    refine (Nat.pow_le_pow_left h1 _).trans ?_
    rw [mul_pow, mul_pow, ← pow_mul W, Nat.mul_comm 7 500000,
      pow_mul W, pow_add, pow_mul n 633980 7]
    exact Nat.mul_le_mul hs (Nat.pow_le_pow_left hw _)
  have hh := Nat.pow_le_pow_left hlo 1000000
  rw [← pow_mul, mul_pow] at hh
  exact (Nat.pow_lt_pow_right hn1 (by decide : 2+633980*7+2470584 < 7*1000000)).not_ge
    (hh.trans ((Nat.mul_le_mul h2 ht).trans_eq (pow_add _ _ _).symm))

private theorem seven {n j p a b W : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p ∈ indices 8) (hcp : ¬ p ∣ a) (hpb : p^16 ∣ b)
    (hz : K ((b:ℤ)-a) (-a) j (n-j) 8 = 0)
    (hf : (K ((b:ℤ)-a) (-a) j (n-j) 7).natAbs^2 ≤ (256*(1024*W))^7)
    (hw : W^500000 ≤ n^633980) :
    K ((b:ℤ)-a) (-a) j (n-j) 7 = 0 := by
  by_contra h
  let F := (K ((b:ℤ)-a) (-a) j (n-j) 7).natAbs
  have hpr := (mem_filter.mp hp).2
  have hpos : 0 < p^16 * F := Nat.mul_pos (Nat.pow_pos hpr.pos) (Int.natAbs_pos.mpr h)
  have hv : Covers j (n-j) (p^16*F) (exponent 7) := by
    intro s t q _ hs ht
    unfold exponent
    split
    · rw [pow_one]
      exact dvd_mul_of_dvd_right (residue_dvd _ _ (by assumption) hs ht) _
    · rw [pow_zero]; exact one_dvd _
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 8) n p
  have hal : exponent 7 (pos p) * depth n 8 p ≤ (p^16*F).factorization p := by
    unfold exponent
    split
    · rw [one_mul]
      exact (hpr.pow_dvd_iff_le_factorization hpos.ne').mp
        (comp_dvd hpr (by omega) hcp hpb (by assumption) (hd p) (by omega) hz)
    · rw [zero_mul]; exact Nat.zero_le _
  have h1 := weighted (M:=7) (D:=0) (E:=7) (C:=p^16*F) hij hj ht hd hbad hal
    (by decide +kernel) (by decide) hpos (by simp) hv
  have hlo : n^7 ≤ 840^7 * F * (p^16 * others n p) := by
    refine h1.trans ?_
    rw [show 840^7 * F * (p^16 * others n p) = 840^7 * (p^16 * F) * others n p by ring]
    refine Nat.mul_le_mul_left _ (prod_le_prod fun q hq => ?_)
    have hq' := (mem_filter.mp (mem_filter.mp hq).1).2
    unfold exponent
    split
    · rw [pow_one]
    · rw [pow_zero]; exact (show 0 < top n 8 q from pow_pos hq'.pos _)
  have hn := large hij hj hbad
  have ht' : (p^16 * others n p)^1000000 ≤ n^2470584 := by
    rw [mul_pow]
    refine (Nat.mul_le_mul (cost (by decide : 0 < 2) hn (mem_range.mp (mem_filter.mp hp).1).le)
      (rest hn (by clear hn; omega) hp)).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by clear hn; omega) (by omega)
  exact numeric hn (by clear hn; omega) hlo ht' hf hw

private theorem primitive {n j a b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hb : 0 < b) (ha : a ≤ b) (hc : a.Coprime b)
    (hden : b^1000000 ≤ n^133980)
    (hdis : Nat.dist (b*j) (a*n) ^ 1000000 ≤ n^633980) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_cases hsmall : b ≤ 2^128
  · by_contra hbad
    exact hbad (Eight.rational_strip hij hj hb ha
      (small_den (by decide) (large hij hj hbad) (by omega) hsmall) hdis)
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
  by_contra hbad
  let x := (b:ℤ)-a
  let y := -(a:ℤ)
  let A := x*j+y*(n-j:ℕ)
  let W := max (A.natAbs^2) (n*b^2)
  have hs : (x+y).natAbs ≤ b := by unfold x y; omega
  have hp : (x*y).natAbs ≤ b^2 := by
    rw [Int.natAbs_mul, pow_two]
    unfold x y
    exact Nat.mul_le_mul (by omega) (by omega)
  have hN : (j:ℤ)+((n-j:ℕ):ℤ) = n := by omega
  have hw : W^500000 ≤ n^633980 := by
    unfold W
    rcases le_total (A.natAbs^2) (n*b^2) with h | h
    · rw [max_eq_right h, mul_pow, ← pow_mul, show 2*500000 = 1000000 by decide]
      exact (Nat.mul_le_mul_left _ hden).trans_eq (pow_add n 500000 133980).symm
    · have he : A = ((b*j:ℕ):ℤ) - ((a*n:ℕ):ℤ) := by
        unfold A x y
        rw [Nat.cast_sub (by omega : j ≤ n), Nat.cast_mul, Nat.cast_mul]
        ring
      rw [max_eq_left h, ← pow_mul, he, show (((b*j:ℕ):ℤ)-((a*n:ℕ):ℤ)).natAbs =
        Nat.dist (b*j) (a*n) by rw [Nat.dist_eq_max_sub_min]; omega]
      exact hdis
  have hu (l : ℕ) (hl : l ≤ 8) :
      (K x y j (n-j) l).natAbs^2 ≤ (256*(1024*W))^l := by
    rw [K, hN]
    exact upper (by omega : 8 ≤ n) hs hp
      (show A.natAbs^2 ≤ 1024*W from (le_max_left _ _).trans
        (Nat.le_mul_of_pos_left _ (by decide)))
      ((le_max_right _ _).trans (Nat.le_mul_of_pos_left _ (by decide))) l hl
  have h8 := Krawtchouk.forced hij hj hbad (Or.inr rfl) (hu 8 le_rfl) hw (by decide)
  obtain ⟨p,hp',hd⟩ := large_factor hb (lt_of_not_ge hsmall)
    (denominator_support hij hj hbad ha' hb hc h8)
  have hcp : ¬p ∣ a := by
    intro hh
    have hu' := Nat.dvd_gcd hh ((dvd_pow_self p (by decide : 16 ≠ 0)).trans hd)
    rw [hc.gcd_eq_one] at hu'
    exact (mem_filter.mp hp').2.not_dvd_one hu'
  have h7 := seven hij hj hbad hp' hcp hd h8 (hu 7 (by decide)) hw
  have hxy : x*y ≠ 0 := by unfold x y; exact mul_ne_zero (by omega) (by omega)
  exact adjacent _ _ _ _ hxy 7 (by omega) h7 h8

end Erdos699.Peaks.Eight.Krawtchouk

namespace Erdos699.Peaks.Eight

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1600000

theorem rational_strip_sharp {n j a b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hb : 0 < b) (ha : a ≤ b)
    (hden : b^1000000 ≤ n^133980)
    (hdis : Nat.dist (b*j) (a*n) ^ 1000000 ≤ n^633980) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hb
  have hb' : (b/g)*g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have ha' : (a/g)*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hu : Nat.dist (b/g*j) (a/g*n) * g = Nat.dist (b*j) (a*n) := by
    rw [← Nat.dist_mul_right, Nat.mul_right_comm (b/g) j g, Nat.mul_right_comm (a/g) n g,
      hb', ha']
  refine Krawtchouk.primitive (a:=a/g) (b:=b/g) hij hj ?_ (Nat.div_le_div_right ha)
    (Nat.coprime_div_gcd_div_gcd hg) ((Nat.pow_le_pow_left (Nat.div_le_self _ _) _).trans hden)
    ((Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right _ hg).trans_eq hu) _).trans hdis)
  exact Nat.pos_of_mul_pos_right (hb'.symm ▸ hb)

end Erdos699.Peaks.Eight
