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

private theorem small_value {n h d : ℕ} (hn : 2^100000000 ≤ n) (hn1 : 1 < n)
    {w : ℕ} (hg : 41*(h+2) + 1000000*(2*(h+2)+28*(h+2)/83-1) < w) (hd : d ≤ 2^(4010*(h+2)) * n^(2*(h+2)+28*(h+2)/83-1)) :
    d^1000000 < n^w := by
  have hw : (2^(4010*(h+2)))^1000000 ≤ n^(41*(h+2)) := by
    refine le_trans ?_ (Nat.pow_le_pow_left hn _)
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by clear * - h; omega)
  refine (Nat.pow_le_pow_left hd _).trans_lt ?_
  rw [mul_pow]
  refine (Nat.mul_le_mul_right _ hw).trans_lt ?_
  rw [← pow_mul, ← pow_add, mul_comm _ 1000000]
  exact Nat.pow_lt_pow_right hn1 (by omega)

/-- For a new order allocation, it suffices to beat the height estimate
in the range not already covered by the large-gap theorem. -/
theorem upper_of_orders {n m j k Z : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (he : pairedProfile (levels n) = pairedProfile (levels m))
    (alloc : ∀ h : ℕ, Z ≤ h → h < 394 → 20 ≤ h ∧ ∃ K : ℕ → ℕ,
      K 2 + K 3 + K 5 + K 7 ≤ 4*h ∧
      41*(h+2) + 1000000*(2*(h+2)+28*(h+2)/83-1) <
        min (K 2*(levels n).a) (h*(levels m).a) + min (K 3*(levels n).b) (h*(levels m).b) +
        min (K 5*(levels n).c) (h*(levels m).c) + min (K 7*(levels n).d) (h*(levels m).d)) :
    m < n^Z := by
  have hx := paired_bounds hij hj hbad
  have hy := paired_bounds hik hk hbad'
  have hn1 : 1 < n := by omega
  have hn0 := Nat.zero_lt_of_lt hn1
  by_contra! h
  let b := Nat.log n m
  have hs : Z ≤ b := Nat.le_log_of_pow_le hn1 h
  have hlm : n^b ≤ m := Nat.pow_log_le_self _ (by omega)
  have hum : m < n^(b+1) := Nat.lt_pow_succ_log_self hn1 m
  by_cases hb : 394 ≤ b
  · let r := b+3+min 1 (b/506)
    refine mixed_abs_gap (r:=r) hij hj hbad hik hk hbad' (paired_overlap hx hy he)
      (by unfold r; omega) ?_ ?_
    · rwa [show r-(3+min 1 (r/510)) = b by unfold r; omega]
    · rwa [show r-(2+min 1 (r/510)) = b+1 by unfold r; omega]
  obtain ⟨hb20,K,hK,hval⟩ := alloc b hs (by omega)
  have hr : 22 ≤ b+2 := by omega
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
    exact small_value hn hn1 hval hw

theorem upper {n m j k L : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (he : pairedProfile (levels n) = pairedProfile (levels m))
    (hl : (⟨L,L,L,L⟩ : Quad).LE (levels n)) : m < n^(span L) := by
  apply upper_of_orders hij hj hbad hik hk hbad' he
  intro b hs _
  obtain ⟨K,hK,hval⟩ := orders (paired_bounds hij hj hbad) (paired_bounds hik hk hbad') he hl
    (levels_max (n:=n) (by clear * - hij hj; omega)) b
  obtain ⟨h20,hgap⟩ := (span_spec L).2 b hs
  exact ⟨h20,K,hK,by omega⟩

end Erdos699.Peaks.Eight.Exact
