module

public import Erdos699.EightColumnHigh5102
import all Erdos699.EightSevenPower5102

/-! # A joint tenth-power bound for the two falling triples in 5102 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Residual
open Slots Nine Finset ShortSpan
set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4200000

theorem stronger_columns5102 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    n^622700 < (7^((n.choose j).factorization 7))^1000000 ∧
    (7^((j*(j-1)*(j-2)).factorization 7))^1000000 < n^47419 ∧
    (7^(((n-j)*(n-j-1)*(n-j-2)).factorization 7))^1000000 < n^47419 := by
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
  have hcap := (column_high5102 hij hj hbad hr).2.2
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

private theorem half_bound {n x : ℕ} (hn : 16 ≤ n) (hx : 2*x < n) : x < n-7 := by
  omega

private theorem product_lt {n a b u : ℕ} (hn : 0 < n) (hu0 : 0 < u)
    (h1024 : u^20 ≤ n) (hl : a^1000000 < n^47419) (hr' : b^1000000 < n^47419) :
    u*(a*b)^10 < n := by
  have hpow : u^100000 ≤ n^5162 := by
    have h := Nat.pow_le_pow_left h1024 5000
    rw [← pow_mul] at h
    exact h.trans (Nat.pow_le_pow_right hn (by decide))
  have hab : (a*b)^1000000 < n^94838 := by
    rw [mul_pow, show 94838 = 47419 + 47419 by decide, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hl hr'
  have h2 : u*(a*b)^10 < n := by
    by_contra! ha
    have hw := Nat.pow_le_pow_left ha 100000
    rw [mul_pow, ← pow_mul] at hw
    have hu := Nat.mul_lt_mul_of_pos_left hab (show 0 < u^100000 from Nat.pow_pos hu0)
    have hv := Nat.mul_le_mul_right (n^94838) hpow
    rw [← pow_add] at hv
    exact (hw.trans_lt hu).not_ge hv
  exact h2

private theorem high_ten {x n k : ℕ} (hx : 0 < x) (hk : 20 ≤ k) (h : x^k ≤ n) :
    x^20 ≤ n := (Nat.pow_le_pow_right hx hk).trans h

private theorem gap_right {n c : ℕ} (hn : 0 < n) (hh : n^622700 < c^1000000) : n < c^2 := by
  by_contra! hc
  have hu := Nat.pow_le_pow_left hc 500000
  rw [← pow_mul] at hu
  exact hh.not_ge (hu.trans (Nat.pow_le_pow_right hn (by decide)))

theorem seven_tenth5102 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    let val := fun x : ℕ => 7^(x.factorization 7)
    let fall := fun x : ℕ => x*(x-1)*(x-2)
    (val (fall j) * val (fall (n-j))) ^ 10 < n-7 ∧
      n < val (n.choose j)^2 := by
  obtain ⟨hh,hl,hr'⟩ := stronger_columns5102 hij hj hbad hr
  let a := 7^((j*(j-1)*(j-2)).factorization 7)
  let b := 7^(((n-j)*(n-j-1)*(n-j-2)).factorization 7)
  let c := 7^((n.choose j).factorization 7)
  have hn : 0 < n := by omega
  have hn16 : 16 ≤ n := by omega
  have h1024 := high_ten (x:=2) (n:=n) (by decide) (by decide : 20 ≤ 500000000)
    (PeakBoundary.triple_large hij hj hbad (Or.inr (Or.inl hr)))
  have h2 := product_lt (a:=a) (b:=b) hn (by decide : 0 < 2) h1024 hl hr'
  change (a*b)^10 < n-7 ∧ n < c^2
  exact ⟨half_bound hn16 h2, gap_right hn hh⟩

end Erdos699.Peaks.Eight.Residual
