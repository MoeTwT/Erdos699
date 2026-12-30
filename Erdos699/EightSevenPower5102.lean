module

public import Erdos699.Eight025Ranges
public import Erdos699.Eight025JointBase
public import Erdos699.EightProjectedRows

/-! # The 7-parts of the two columns in placement 5102 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Residual
open Slots Nine Finset ShortSpan
set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4200000

private theorem triple_cap {x a : ℕ} (hx : 2 < x)
    (h : ∀ s ≤ 2, ¬7^(a+1) ∣ x-s) :
    (x*(x-1)*(x-2)).factorization 7 ≤ a := by
  have hp : Nat.Prime 7 := by decide
  have hq : Prime (7 : ℕ) := hp.prime
  by_contra! he
  have hx0 : 0 < x := by omega
  have hx1 : 0 < x-1 := by omega
  have hx2 : 0 < x-2 := by omega
  have hd := (hp.pow_dvd_iff_le_factorization (show x*(x-1)*(x-2) ≠ 0 by positivity)).mpr he
  by_cases h2 : 7 ∣ x-2
  · have h0 : ¬7 ∣ x := by omega
    have h1 : ¬7 ∣ x-1 := by omega
    exact h 2 le_rfl (hq.pow_dvd_of_dvd_mul_left _ (fun hm =>
      (hp.dvd_mul.mp hm).elim h0 h1) hd)
  have hm := hq.pow_dvd_of_dvd_mul_right _ h2 hd
  by_cases h1 : 7 ∣ x-1
  · exact h 1 (by decide) (hq.pow_dvd_of_dvd_mul_left _ (by omega) hm)
  exact h 0 (by decide) (hq.pow_dvd_of_dvd_mul_right _ h1 hm)

theorem seven_columns5102 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    n^622700 < (7^((n.choose j).factorization 7))^1000000 ∧
    (7^((j*(j-1)*(j-2)).factorization 7))^1000000 < n^221900 ∧
    (7^(((n-j)*(n-j-1)*(n-j-2)).factorization 7))^1000000 < n^221900 := by
  have hp : Nat.Prime 7 := by decide
  have hn : 1 < n := by omega
  have hslot : slot n 7 = 2 := congrArg Quad.d ((slot_pack hij hj hbad).trans hr)
  have hb := (sharp_score hij hj hbad (Or.inr (Or.inl hr))).1
  rw [hr] at hb
  have hl : 622700 ≤ effective n j (slot n 7) 7 := hb.2.2.2
  have hlo : n^622700 < part n j 7 ^ 1000000 :=
    (Nat.pow_le_pow_right (by omega : 0 < n) hl).trans_lt
      (part_lower (p:=7) (by omega : 0 < effective n j (slot n 7) 7))
  have hs : shared n j (slot n 7) 7 < depth n 8 7 := by
    by_contra! h
    rw [part, remainderPow, Nat.sub_eq_zero_of_le h, pow_zero, one_pow] at hlo
    exact (Nat.one_le_pow _ n (by omega)).not_gt hlo
  have hup : top n 8 7 ^ 1000000 ≤ n^844600 := by
    have hm : top n 8 7 ≤ top n 9 7 :=
      Nat.pow_le_pow_right hp.pos (Finset.sup_le fun s h =>
        le_sup (f:=fun t => (n-t).factorization 7) (range_mono (by decide : 8 ≤ 9) h))
    apply (Nat.pow_le_pow_left hm _).trans
    apply (Nat.le_pow_clog hn _).trans
    apply Nat.pow_le_pow_right (by omega)
    have hu : low 9 1000000 n 7 ≤ 844599 :=
      (Quint.TwentyFive.Projected.peak_limits hij hj hbad hr).2.1.2.2.2
    change levelAt 9 1000000 n 7 - 1 ≤ 844599 at hu
    change levelAt 9 1000000 n 7 ≤ 844600
    omega
  have hcap : sharedPower n j 7 ^ 1000000 < n^221900 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=n^622700)
    rw [← pow_add]
    have hc := Nat.mul_lt_mul_of_pos_right hlo
      (show 0 < sharedPower n j 7 ^ 1000000 by unfold sharedPower; positivity)
    rw [← mul_pow, shared_split (by omega : 8 ≤ n)] at hc
    exact hc.trans_le hup
  have hslt := (slot_lt n 7).trans_le (by omega : 8 ≤ n)
  have hn7 := slot_dvd n 7
  have hchoose : 7^(depth n 8 7 - shared n j (slot n 7) 7) ∣ n.choose j :=
    residual_dvd_choose hp (by omega) hslt hn7
  have hcarry := residual_carry (j:=j) hp hslt hn7 (Nat.lt_succ_self _) hs
  let a := shared n j (slot n 7) 7
  have hm : ∀ s ≤ 2, ¬7^(a+1) ∣ j-s := by
    intro s h hd
    have he : j % 7^(a+1) = s % 7^(a+1) :=
      ((Nat.modEq_iff_dvd' (by omega : s ≤ j)).mpr hd).symm
    exact hcarry.not_ge (he.trans_le ((Nat.mod_le _ _).trans (h.trans_eq hslot.symm)))
  have hc : ∀ s ≤ 2, ¬7^(a+1) ∣ n-j-s := by
    intro s h hd
    have hu : 7^(a+1) ∣ n-slot n 7 := (pow_dvd_pow 7 hs).trans hn7
    have hd' := Nat.dvd_sub hu hd
    rw [show n-slot n 7-(n-j-s) = j-(2-s) by omega] at hd'
    exact hm (2-s) (by omega) hd'
  refine ⟨hlo.trans_le (Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.pos
    ((hp.pow_dvd_iff_le_factorization (Nat.choose_pos (by omega : j ≤ n)).ne').mp hchoose)) _),
    lt_of_le_of_lt ?_ hcap, lt_of_le_of_lt ?_ hcap⟩
  · exact Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.pos (triple_cap (by omega) hm)) _
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.pos (triple_cap (by omega) hc)) _

end Erdos699.Peaks.Eight.Residual
