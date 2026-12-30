module

public import Erdos699.EightPairDifference
public import Erdos699.EightPascalTerminal

/-! # Common lines for the two columns

The tag 7+2s-t represents the signed shift 2s-t without truncation.
The full power at a cell already divides the corresponding difference,
even when no further digits can be charged.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LiftDigit
open PascalBlock Finset Residual Slots
set_option Elab.async false
set_option maxHeartbeats 2200000

def tag (t s : ℕ) := 7 + 2*s - t

def line (n j l : ℕ) := n-2*j+l-7

def lines (n j : ℕ) (L : Finset ℕ) := ∏ l ∈ L, line n j l

theorem line_eq {n j t s : ℕ} (hg : 2*j+7 ≤ n) (ht : t < 8) :
    line n j (tag t s) = n-2*j+2*s-t := by
  unfold line tag
  omega

theorem base_line {n j t s q : ℕ} (hg : 2*j+7 ≤ n) (ht : t < 8)
    (hn : n % q = t) (hj : j % q = s) : q ∣ line n j (tag t s) := by
  have hn' : q ∣ n-t := by rw [← hn]; exact Nat.dvd_sub_mod _
  have hj' : q ∣ j-s := by rw [← hj]; exact Nat.dvd_sub_mod _
  have hsj : s ≤ j := hj.symm.trans_le (Nat.mod_le _ _)
  rw [line_eq hg ht, show n-2*j+2*s-t = n-t-2*(j-s) by omega]
  exact Nat.dvd_sub hn' (dvd_mul_of_dvd_right hj' _)

theorem line_product_le {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) {L : Finset ℕ}
    (hl : ∀ l ∈ L, l ≤ 14) : lines n j L ≤ n^L.card := by
  rw [lines, ← prod_const]
  apply prod_le_prod
  intro l hm
  have := hl l hm
  unfold line
  omega

theorem product_coprime {n j : ℕ} {S : Finset ℕ}
    (hp : ∀ p ∈ S, p.Prime ∧ 8 < p) (f : ℕ → ℕ) :
    Nat.Coprime (∏ p ∈ S, p ^ f p) (720 * sharedMass n j) := by
  apply Nat.Coprime.prod_left
  intro p h
  obtain ⟨hp',hp8⟩ := hp p h
  apply Nat.Coprime.pow_left
  apply hp'.coprime_iff_not_dvd.mpr
  intro hd
  rcases hp'.dvd_mul.mp hd with h|h
  · have := hp'.dvd_factorial.mp (show p ∣ Nat.factorial 6 from h)
    omega
  obtain ⟨q,hq,hpq⟩ := (hp'.prime.dvd_finsetProd_iff _).mp h
  have := Nat.le_of_dvd (mem_filter.mp hq).2.pos (hp'.dvd_of_dvd_pow hpq)
  have := mem_range.mp (mem_filter.mp hq).1
  omega

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include hij hj hbad

theorem central_gap : 2*j+7 < n := by
  by_contra! h
  have ht := PairMass.no_linear hij hj hbad (A:=1) (B:=-2) (by decide) (by decide) (by omega)
  omega

theorem lines_pos (L : Finset ℕ) : 0 < lines n j L := by
  have hg := central_gap hij hj hbad
  apply prod_pos
  intro l _
  unfold line
  omega

omit hbad in
theorem center_pos : 0 < rest8 n j 4 := by
  have hx (x : ℕ) (h : 8 < x) : 0 < axisRest n x 4 := by
    apply prod_pos
    intro s hs
    have := mem_range.mp hs
    exact Nat.div_pos (Nat.le_of_dvd (by omega : 0 < x-s) (Aligned.part_dvd n x s))
      (Aligned.part_pos (by omega))
  exact Nat.mul_pos (hx _ hij) (hx _ (by omega))

end Erdos699.Peaks.Eight.LiftDigit
