module

public import Erdos699.EightTransfer
public import Erdos699.EightAdaptiveGap
import all Erdos699.EightAdaptiveGap
import all Erdos699.EightAdaptiveHeight

/-!
# A variable upper bound on the ratio of logarithms

The same order allocation works for independent offsets at the four
primes. Below the old cutoff only the small-degree interpolation range
is needed. Above it we retain the earlier uniform argument.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Transfer
open Slots Nine Abs Polynomial Adaptive

set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

/-- The old 2061 argument used 4 h + 4 orders to reach 2,380,000 h.
With the same numerical inputs the general lemma uses one fewer. -/
theorem recover2061 {x y : Quad} (hx : Residual.ranges x) (hy : Residual.ranges y)
    (ho : 2302000 ≤ min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d) (h : ℕ) :
    ∃ K : ℕ → ℕ, K 2 + K 3 + K 5 + K 7 ≤ 4*h+3 ∧
      2380291*h ≤ min (K 2*x.a) (h*y.a) + min (K 3*x.b) (h*y.b) +
        min (K 5*x.c) (h*y.c) + min (K 7*x.d) (h*y.d) := by
  refine four_orders (T:=2590000) (L:=271845) ho ?_ ?_ (by decide) ?_ ?_ h
  all_goals
    simp only [Residual.ranges, Quad.LE, Quad.sum] at hx hy ⊢
    omega

private theorem small_value {n h d L : ℕ} (hn : 2^100000000 ≤ n) (hn1 : 1 < n)
    (hs : span L ≤ h) (hd : d ≤ 2^(4010*(h+3)) * n^(2*(h+3)+28*(h+3)/83-2)) :
    d^1000000 < n^((2350000+bonus L)*h) := by
  have hw : (2^(4010*(h+3)))^1000000 ≤ n^(41*(h+3)) := by
    refine le_trans ?_ (Nat.pow_le_pow_left hn _)
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by clear * - h; omega)
  refine (Nat.pow_le_pow_left hd _).trans_lt ?_
  rw [mul_pow]
  refine (Nat.mul_le_mul_right _ hw).trans_lt ?_
  rw [← pow_mul, ← pow_add, mul_comm _ 1000000]
  exact Nat.pow_lt_pow_right hn1 (budget hs)

private theorem vanish {n m h i : ℕ} {K : ℕ → ℕ} {A B D : ℤ[X]}
    (hn : 0 < n) (hlm : n^h ≤ m)
    (hv : ∀ p ∈ indices 8, ∃ s t : ℕ, s ≤ n ∧ t ≤ m ∧ top n 9 p ∣ n-s ∧ top m 9 p ∣ m-t ∧
      ∀ j < K p + 2, jet (form A B D t) s j = 0)
    (hi : i < 3)
    (hu : let g := fun p => min (K p*low 9 1000000 n p) (h*low 9 1000000 m p)
          (jet (form A B D m) n i).natAbs^1000000 < n^(g 2 + g 3 + g 5 + g 7)) :
    jet (form A B D m) n i = 0 := by
  by_contra hne
  have hd (p : ℕ) (hp : p ∈ indices 8) : Adaptive.factor n m K p ∣ (jet (form A B D m) n i).natAbs := by
    obtain ⟨s,t,hs,ht,h1,h2,hz⟩ := hv p hp
    exact Adaptive.factor_dvd (r:=3) hs ht h1 h2 hz hi
  have hprod := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Adaptive.product_dvd hd)
  have fh (p : ℕ) (hp : 0 < p) := Adaptive.factor_lower K hn hp hlm
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (fh 2 (by decide)) (fh 3 (by decide))) (fh 5 (by decide))) (fh 7 (by decide))
  rw [← pow_add, ← pow_add, ← pow_add, ← mul_pow, ← mul_pow, ← mul_pow] at hh
  exact hu.not_ge (hh.trans (Nat.pow_le_pow_left hprod _))

theorem upper {n m j k L : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (he : pairedProfile (levels n) = pairedProfile (levels m))
    (hl : (⟨L,L,L,L⟩ : Quad).LE (levels n)) : m < n^(span L) := by
  have hx := paired_bounds hij hj hbad
  have hy := paired_bounds hik hk hbad'
  have hn1 : 1 < n := by omega
  have hn0 := Nat.zero_lt_of_lt hn1
  by_contra! h
  let b := Nat.log n m
  have hs : span L ≤ b := Nat.le_log_of_pow_le hn1 h
  have hlm : n^b ≤ m := Nat.pow_log_le_self _ (by omega)
  have hum : m < n^(b+1) := Nat.lt_pow_succ_log_self hn1 m
  by_cases hb : 394 ≤ b
  · let r := b+3+min 1 (b/506)
    refine mixed_abs_gap (r:=r) hij hj hbad hik hk hbad' (paired_overlap hx hy he)
      (by unfold r; omega) ?_ ?_
    · rwa [show r-(3+min 1 (r/510)) = b by unfold r; omega]
    · rwa [show r-(2+min 1 (r/510)) = b+1 by unfold r; omega]
  have hr : 119 ≤ b+3 := by unfold span at hs; omega
  obtain ⟨K,hK,hval⟩ := orders hx hy he hl (levels_max (n:=n) (by clear * - hij hj; omega)) b
  have hp : ∀ a, primeFor a ∈ indices 8 := by decide +kernel
  let s := fun a => n % (primeFor a)^3
  let t := fun a => m % (primeFor a)^3
  have hn' (a : Fin 4) : s a < 8 := (abs_position hij hj hbad (hp a)).1
  have hm' (a : Fin 4) : t a < 8 := (abs_position hik hk hbad' (hp a)).1
  obtain ⟨A,B,D,hA,hB,hD,ha,hb',hd,hne,hz⟩ :=
    Adaptive.interpolate hr (fun p => K p + 2) (by omega) s t hn' hm'
  have hq : (b+3)/510 = 0 := by omega
  have hmin : min 1 ((b+3)/510) = 0 := by omega
  have hlow : n^(b+3-(3+min 1 ((b+3)/510))) ≤ m := by rw [hmin,add_zero,Nat.add_sub_cancel]; exact hlm
  have hu : m < n^(b+3-(2+min 1 ((b+3)/510))) := by
    rwa [show b+3-(2+min 1 ((b+3)/510)) = b+1 by omega]
  have hn := large hij hj hbad
  apply Adaptive.impossible hr hn hlow hA hB hD ha hb' hd hne
  apply jet_dvd
  intro i hi
  rw [hq] at hi
  refine vanish (h:=b) (K:=K) hn0 hlm ?_ hi ?_
  · intro p hp'
    obtain ⟨a,ha'⟩ : ∃ a, primeFor a = p := by
      rcases four_cases hp' with rfl|rfl|rfl|rfl <;> decide +kernel
    refine ⟨n % p^3, m % p^3, Nat.mod_le _ _, Nat.mod_le _ _,
      (abs_position hij hj hbad hp').2, (abs_position hik hk hbad' hp').2, ?_⟩
    simpa only [s,t,ha'] using hz a
  · have hw := Adaptive.height_raw hn0 hr hu hA hB hD ha hb' hd i
    rw [hmin,add_zero] at hw
    exact (small_value hn hn1 hs hw).trans_le (Nat.pow_le_pow_right hn0 hval)

end Erdos699.Peaks.Eight.Transfer
