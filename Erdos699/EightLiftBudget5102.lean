module

public import Erdos699.EightLiftDigit
public import Erdos699.EightHighTotal5102
import all Erdos699.EightExactRowProduct
import all Erdos699.EightSupport5102
import all Erdos699.EightResidualBounds

/-! # A simultaneous test for higher base-p digits in placement 5102

Strip the aligned powers from both sets of column factors. The
degree-87 interpolation bounds the remaining weighted product.
Whenever n mod p^(e+r) is p^e+t with t at most three, at least
r extra powers of p must occur in one of these remaining factors.
The resulting test only needs the row number n.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LiftDigit
open Aligned Finset Slots Nine FlatThree.P87

set_option Elab.async false
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 2000000000

def remainder (n x : ℕ) := ∏ s ∈ range 8, ((x-s) / part n x s) ^ axis s

def both (n j : ℕ) := remainder n j * remainder n (n-j)

private theorem remaining_le {n x : ℕ} (hxn : x ≤ n) :
    axisPart n x axis * remainder n x ≤ n^87 := by
  have hs : ∑ s ∈ range 8, axis s = 87 := by decide +kernel
  rw [axisPart,remainder,← prod_mul_distrib,← hs,← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro s _
  rw [← mul_pow,Nat.mul_div_cancel' (part_dvd n x s)]
  exact Nat.pow_le_pow_left ((Nat.sub_le x s).trans hxn) _

private theorem remaining_pos {n x : ℕ} (hx : 8 < x) : 0 < remainder n x := by
  apply prod_pos
  intro s hs
  have h := mem_range.mp hs
  exact pow_pos (Nat.div_pos (Nat.le_of_dvd (by omega : 0 < x-s) (part_dvd n x s))
    (part_pos (by omega))) _

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

include hij hj hbad hr in
theorem aligned_high :
    n^171249682 < pairedPart n j axis ^ 1000000 := by
  obtain ⟨pos,ht,hd,hw⟩ := Residual.positions hij hj hbad hr
  have hcap := (PeakBoundary.high_total5102 hij hj hbad hr).2
  have hn := large hij hj hbad
  obtain ⟨F,hF,hb,hv⟩ := aligned_witness hij hj hn
  have h := Aligned.weighted (M:=444) (E:=357) hij hj ht hd hbad
    (by decide +kernel) (by decide) hF hb hv
  have hu : 840^444 * (pairedPart n j axis * 2^1585) ≤ 2^5899 * pairedPart n j axis := by
    rw [Nat.mul_comm (pairedPart n j axis), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  by_contra! hsmall
  have hl := Ord5102.scaled (pos:=pos) (m:=m) hn (by clear * - hij hj; omega) hsmall
    (h.trans (Nat.mul_le_mul_right _ hu))
  rw [hw] at hl
  change 357000000 ≤ 171249682 + Quad.dot ⟨33,77,91,58⟩ (levels n) + 259 + 58 at hl
  simp only [Quad.dot] at hl
  clear * - hl hcap
  omega

include hij hj hbad hr in
theorem residual_budget : both n j ^ 1000000 < n^2750318 := by
  have h := Nat.mul_le_mul (remaining_le (by omega : j ≤ n)) (remaining_le (Nat.sub_le n j))
  rw [Nat.mul_mul_mul_comm,← pow_add] at h
  change pairedPart n j axis * both n j ≤ n^174 at h
  by_contra! hh
  have hlt := (Nat.mul_lt_mul_of_pos_right (aligned_high hij hj hbad hr)
    (pow_pos (by omega : 0 < n) 2750318)).trans_le (Nat.mul_le_mul_left _ hh)
  rw [← pow_add,← mul_pow] at hlt
  have hu := Nat.pow_le_pow_left h 1000000
  rw [← pow_mul] at hu
  exact hlt.not_ge hu

include hij hj hbad in
theorem residue_dvd {p e r t : ℕ} (hp : p.Prime) (hp8 : 8 < p)
    (ht : t < 4) (he : 0 < e) (hr' : 0 < r) (hd : n % p^(e+r) = p^e+t) :
    p^(r * axis t) ∣ both n j := by
  obtain ⟨x,s,hx,hs,hdx⟩ := one_side hij hj hbad hp hp8 (by omega : t < 8) he hr' hd
  have ha : axis t ≤ axis s := by
    clear * - ht hs
    interval_cases t <;> interval_cases s <;> decide +kernel
  have hl := excess (by omega : 8 < x) (by omega : x ≤ n) hp hp8 (by omega : t < 8)
    he hr' hd (by omega : s < 4) hdx
  have hrem : p^(r * axis t) ∣ remainder n x := by
    rw [pow_mul]
    exact ((pow_dvd_pow_of_dvd hl _).trans (pow_dvd_pow _ ha)).trans
      (dvd_prod_of_mem (fun a => ((x-a) / part n x a)^axis a)
        (mem_range.mpr (by omega : s < 8)))
  rcases hx with rfl|rfl
  · exact dvd_mul_of_dvd_left hrem _
  exact dvd_mul_of_dvd_right hrem _

include hij hj hbad hr in
theorem joint_digits (S : Finset ℕ) (t e r : ℕ → ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 8 < p ∧ t p < 4 ∧ 0 < e p ∧ 0 < r p ∧
      n % p^(e p+r p) = p^(e p)+t p) :
    (∏ p ∈ S, p^(r p * axis (t p)))^1000000 < n^2750318 := by
  have hd : (∏ p ∈ S, p^(r p * axis (t p))) ∣ both n j := by
    apply RowProduct.combine
    · intro p hp q hq hne
      exact ((Nat.coprime_primes (hs p hp).1 (hs q hq).1).mpr hne).pow _ _
    intro p hp
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hs p hp
    exact residue_dvd hij hj hbad h1 h2 h3 h4 h5 h6
  have hpos : 0 < both n j := Nat.mul_pos (remaining_pos hij) (remaining_pos (by omega))
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd hpos hd) _).trans_lt
    (residual_budget hij hj hbad hr)

end Erdos699.Peaks.Eight.LiftDigit
