module

public import Erdos699.EightSpanReserve
public import Erdos699.EightShortBand
import all Erdos699.EightShortBand
import all Erdos699.EightAdaptiveGap

/-!
# Paying for the three Taylor coefficients separately

The order i coefficient loses i powers of the first argument in
the height estimate. On the divisibility side use exactly K(p)-i
orders at the prime p, with natural subtraction also allowing K(p)<i.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Span.Jets
open Slots Nine Abs Polynomial Adaptive

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4000000

private theorem arch {n m r e : ℕ} (he : 100000000 ≤ e) (hn : 2^e ≤ n) (hr : 22 ≤ r)
    (hum : m < n^(r-1)) {A B D : ℤ[X]}
    (hA : A.natDegree ≤ (2*r+28*r/83-1)) (hB : B.natDegree ≤ (r+28*r/83))
    (hD : D.natDegree ≤ (28*r/83+1))
    (ha : ∀ j, (A.coeff j).natAbs ≤ 2^(4000*r))
    (hb : ∀ j, (B.coeff j).natAbs ≤ 2^(4000*r))
    (hd : ∀ j, (D.coeff j).natAbs ≤ 2^(4000*r)) (i : ℕ) :
    (jet (form A B D m) n i).natAbs^1000000 <
      n^(41*r+1000000*(2*r+28*r/83-1-i)) := by
  have hn0 : 0 < n := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn
  refine (Nat.pow_le_pow_left (ShortSpan.raw_height_save hn0 hum.le hA (B:=B) (D:=D)
    (by clear * - hr hB; omega) (by clear * - hr hD; omega) ha hb hd i) _).trans_lt ?_
  rw [Nat.add_comm (41*r)]
  exact ShortSpan.scale_save (by decide : 1 < (2:ℕ)) hn (by
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ he)
    clear * - hr
    omega)

theorem upper_of_orders {n m j k Z : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (he : pairedProfile (levels n) = pairedProfile (levels m))
    (alloc : ∀ h : ℕ, Z ≤ h → h < 394 → 20 ≤ h ∧ ∃ K : ℕ → ℕ,
      K 2 + K 3 + K 5 + K 7 ≤ 4*(h+2) ∧
      ∀ i < 3, 41*(h+2) + 1000000*(2*(h+2)+28*(h+2)/83-1-i) ≤
        value (levels n) (levels m) h (fun p => K p - i)) :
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
    ShortSpan.interpolate_orders hr K hK s t hn' hm'
  have hq : (b+2)/510 = 0 := by omega
  have hlow : n^(b+2-2) ≤ m := by rwa [Nat.add_sub_cancel]
  have hu : m < n^(b+2-1) := hum
  have hn := large hij hj hbad
  apply ShortSpan.impossible hr hn hlow hA hB hD ha hb' hd hne
  apply jet_dvd
  intro i hi
  rw [hq] at hi
  have hupper := arch le_rfl hn hr hu hA hB hD ha hb' hd i
  let L := fun p => K p - i
  by_contra hnz
  have hfac (p : ℕ) (hp' : p ∈ indices 8) :
      factor n m L p ∣ (jet (form A B D m) n i).natAbs := by
    obtain ⟨a,ha'⟩ : ∃ a, primeFor a = p := by
      rcases four_cases hp' with rfl|rfl|rfl|rfl <;> decide +kernel
    by_cases hi' : i ≤ K p
    · refine ShortSpan.jet_factor (Nat.mod_le n (p^3)) (Nat.mod_le m (p^3))
        (abs_position hij hj hbad hp').2 (abs_position hik hk hbad' hp').2 ?_
      rw [show L p+i = K p from Nat.sub_add_cancel hi']
      simpa only [s,t,ha'] using hz a
    simp [Adaptive.factor,L,Nat.sub_eq_zero_of_le (le_of_not_ge hi')]
  have hprod := Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) (product_dvd hfac)
  have fh (p : ℕ) (hp' : 0 < p) := factor_lower L hn0 hp' hlm
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (fh 2 (by decide)) (fh 3 (by decide))) (fh 5 (by decide))) (fh 7 (by decide))
  rw [← pow_add, ← pow_add, ← pow_add, ← mul_pow, ← mul_pow, ← mul_pow] at hh
  exact hupper.not_ge ((Nat.pow_le_pow_right hn0 (hval i hi)).trans
    (hh.trans (Nat.pow_le_pow_left hprod _)))

end Erdos699.Peaks.Eight.Span.Jets
