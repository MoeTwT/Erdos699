module

public import Erdos699.EightExactBudget
public import Erdos699.EightTransferGap
public import Erdos699.ShortOrders
public import Erdos699.EightShortHeight
import all Erdos699.EightShortHeight
import all Erdos699.EightTransferGap

/-!
# Combining unequal orders with the shorter interpolation space

The positions and the second indices of the two rows may all differ.
Use the old estimate once the logarithmic ratio reaches its former bound.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Exact
open Slots Nine Abs Polynomial Adaptive

set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

private theorem small_value {n h d L : ℕ} (hn : 2^100000000 ≤ n) (hn1 : 1 < n)
    {w : ℕ} (hs : span L ≤ h) (hg : (2350000+Transfer.bonus L)*h ≤ w+3*L) (hd : d ≤ 2^(4010*(h+2)) * n^(2*(h+2)+28*(h+2)/83-1)) :
    d^1000000 < n^w := by
  have hw : (2^(4010*(h+2)))^1000000 ≤ n^(41*(h+2)) := by
    refine le_trans ?_ (Nat.pow_le_pow_left hn _)
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by clear * - h; omega)
  refine (Nat.pow_le_pow_left hd _).trans_lt ?_
  rw [mul_pow]
  refine (Nat.mul_le_mul_right _ hw).trans_lt ?_
  rw [← pow_mul, ← pow_add, mul_comm _ 1000000]
  exact Nat.pow_lt_pow_right hn1 (by have := ((span_spec L).2 h hs).2; omega)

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
  have hr : 22 ≤ b+2 := by have := ((span_spec L).2 b hs).1; omega
  obtain ⟨K,hK,hval⟩ := orders hx hy he hl (levels_max (n:=n) (by clear * - hij hj; omega)) b
  have hp : ∀ a, primeFor a ∈ indices 8 := by decide +kernel
  let s := fun a => n % (primeFor a)^3
  let t := fun a => m % (primeFor a)^3
  have hn' (a : Fin 4) : s a < 8 := (abs_position hij hj hbad (hp a)).1
  have hm' (a : Fin 4) : t a < 8 := (abs_position hik hk hbad' (hp a)).1
  obtain ⟨A,B,D,hA,hB,hD,ha,hb',hd,hne,hz⟩ :=
    ShortSpan.interpolate_orders hr (fun p => K p + 2) (by omega) s t hn' hm'
  have hq : (b+2)/510 = 0 := by omega
  have hlow : n^(b+2-2) ≤ m := by rwa [Nat.add_sub_cancel]
  have hu : m < n^(b+2-1) := hum
  have hn := large hij hj hbad
  apply ShortSpan.impossible hr hn hlow hA hB hD ha hb' hd hne
  apply jet_dvd
  intro i hi
  rw [hq] at hi
  refine Transfer.vanish (h:=b) (K:=K) hn0 hlm ?_ hi ?_
  · intro p hp'
    obtain ⟨a,ha'⟩ : ∃ a, primeFor a = p := by
      rcases four_cases hp' with rfl|rfl|rfl|rfl <;> decide +kernel
    refine ⟨n % p^3, m % p^3, Nat.mod_le _ _, Nat.mod_le _ _,
      (abs_position hij hj hbad hp').2, (abs_position hik hk hbad' hp').2, ?_⟩
    simpa only [s,t,ha'] using hz a
  · have hw := ShortSpan.height_raw hn0 hr hu hA hB hD ha hb' hd i
    exact small_value hn hn1 hs hval hw

end Erdos699.Peaks.Eight.Exact
