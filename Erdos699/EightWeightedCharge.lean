module

public import Erdos699.EightWeightedBox
public import Erdos699.EightDecicRoot
import Erdos699.Eight025ConicForce
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Forcing a zero by nonuniform jets

At each point remove the gcd with 420 once, before raising to its
prescribed order. The remaining parts are pairwise coprime. This gives
a linear loss in the sum of orders, even with many points.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1100000

private theorem stripped_coprime {x y : ℕ} (hx : 0 < x) (h : Nat.gcd x y ∣ 420) :
    Nat.Coprime (x / Nat.gcd x 420) (y / Nat.gcd y 420) := by
  refine Nat.Coprime.of_dvd ?_ ?_
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left y hx))
  · exact Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h)
  · exact Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) h)

private theorem combine_coprime {α : Type} {S : Finset α} {A : α → ℕ} {X : ℕ}
    (hp : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nat.Coprime (A p) (A q))
    (hd : ∀ p ∈ S, A p ∣ X) : (∏ p ∈ S, A p) ∣ X := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    have hi := mem_insert_self p S
    have hs := subset_insert p S
    rw [prod_insert h]
    have hc : Nat.Coprime (A p) (∏ q ∈ S, A q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact hp p hi q (hs hq) (fun e => h (e.symm ▸ hq))
    exact hc.mul_dvd_of_dvd_of_dvd (hd p hi)
      (ih (fun a ha b hb => hp a (hs ha) b (hs hb)) (fun q hq => hd q (hs hq)))

/-- The overlap loss for arbitrary orders grows only with the total order. -/
theorem weighted_grid_overlap {n j X : ℕ} {S : Finset GridPt} {m : GridPt → ℕ}
    (hn : 8 ≤ n) (hj : 8 ≤ j) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (hd : ∀ p ∈ S, (Nat.gcd (n-p.1) (j-p.2))^(m p) ∣ X) :
    (∏ p ∈ S, (Nat.gcd (n-p.1) (j-p.2))^(m p)) ∣ 420^(∑ p ∈ S, m p) * X := by
  let g (p : GridPt) := Nat.gcd (n-p.1) (j-p.2)
  let a (p : GridPt) := g p / Nat.gcd (g p) 420
  have hc (p : GridPt) (hp : p ∈ S) (q : GridPt) (hq : q ∈ S) (hne : p ≠ q) :
      Nat.Coprime ((a p)^(m p)) ((a q)^(m q)) := by
    apply Nat.Coprime.pow
    have hx := (hg p hp).1
    apply stripped_coprime (Nat.gcd_pos_of_pos_left _ (by omega))
    by_cases h : p.1 = q.1
    · exact Conic025.overlap hj (hg p hp).2 (hg q hq).2 (fun hy => hne (Prod.ext h hy))
        (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    exact Conic025.overlap hn (hg p hp).1 (hg q hq).1 h
      (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hd' : (∏ p ∈ S, (a p)^(m p)) ∣ X := by
    apply combine_coprime hc
    intro p hp
    exact (pow_dvd_pow_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) _).trans (hd p hp)
  refine dvd_trans ?_ (Nat.mul_dvd_mul (dvd_refl _) hd')
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  apply prod_dvd_prod_of_dvd
  intro p _
  rw [← mul_pow]
  apply pow_dvd_pow_of_dvd
  change g p ∣ 420 * a p
  have he : Nat.gcd (g p) 420 * a p = g p := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  exact he ▸ Nat.mul_dvd_mul (Nat.gcd_dvd_right (g p) 420) (dvd_refl (a p))

private theorem weighted_absorb {a n k w g z : ℕ}
    (hn : a^500000000 ≤ n) (hw : w ≤ a^5000) (hz : z ≤ n^k)
    (hd : g ≤ w*z) : g^1000000 ≤ n^(1000000*k+10) := by
  have hw' : w^1000000 ≤ n^10 := by
    refine (Nat.pow_le_pow_left hw _).trans (le_trans ?_ (Nat.pow_le_pow_left hn 10))
    rw [← pow_mul, ← pow_mul]
  apply (Nat.pow_le_pow_left hd _).trans
  rw [mul_pow, Nat.mul_comm 1000000, pow_add, pow_mul, Nat.mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hz _) hw'

/-- A loss of ten millionths suffices for all the coefficients and overlaps. -/
theorem weighted_root {n j k : ℕ} {S : Finset GridPt} {m : GridPt → ℕ} {F : Biv}
    (hn : 2^500000000 ≤ n) (hj : 8 ≤ j) (hjn : j ≤ n)
    (hk : k ≤ 12) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (hm : ∑ p ∈ S, m p ≤ 90)
    (hw : n^(1000000*k+10) < (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2) ^ m p)^1000000)
    (df : F.totalDegree ≤ k) (bf : ∀ d, (F.coeff d).natAbs ≤ 2^3900)
    (hz : ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p →
      (shiftAt ![(p.1 : ℤ), (p.2 : ℤ)] F).coeff d = 0) :
    eval ![(n:ℤ),(j:ℤ)] F = 0 := by
  by_contra hne
  have hn8 := hj.trans hjn
  have hc : (indices k).card ≤ 2^7 := by
    rw [Multi.size, Multi.triangle]
    exact (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hk 1)
      (Nat.add_le_add_right hk 2))).trans (by decide)
  have hv := grid_value df bf hc ((show 0 < 8 by decide).trans_le hn8) hjn
  have hd := weighted_grid_overlap (m := m) hn8 hj hg (fun p hp =>
    eval_dvd_jet ((hg p hp).1.le.trans hn8) ((hg p hp).2.le.trans hj) (hz p hp))
  have hl : 420^(∑ p ∈ S, m p) * 2^(7+3900) ≤ 2^5000 := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 420 ≤ 2^9) _)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by clear * - hm; omega)
  apply hw.not_ge
  refine weighted_absorb hn hl (le_refl _) ?_
  rw [Nat.mul_assoc]
  exact (Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) (Int.natAbs_pos.mpr hne)) hd).trans
    (Nat.mul_le_mul_left _ hv)

private theorem order_cost {S : Finset GridPt} {m : GridPt → ℕ} {k : ℕ} (hk : k ≤ 12)
    {T : Finset Exp2} (ht : (∑ p ∈ S, m p * (m p + 1) / 2) + T.card < Multi.triangle k) :
    ∑ p ∈ S, m p ≤ 90 := by
  have hc : Multi.triangle k ≤ 91 := Nat.div_le_div_right
    (Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hk 2))
  refine le_trans (b := ∑ p ∈ S, m p * (m p + 1) / 2) ?_ (by omega)
  refine sum_le_sum fun p _ => ?_
  by_cases h : m p = 0
  · rw [h]
  have h' := Nat.mul_le_mul_left (m p) (show 2 ≤ m p + 1 by omega)
  omega

/-- Construct a nonzero bounded equation, with prescribed zero coefficients
and orders, that vanishes at the candidate. -/
theorem weighted_root_exists {n j k : ℕ} {S : Finset GridPt} {m : GridPt → ℕ}
    (hn : 2^500000000 ≤ n) (hj : 8 ≤ j) (hjn : j ≤ n)
    (hk : k ≤ 12) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    {T : Finset Exp2} (ht : (∑ p ∈ S, m p * (m p + 1) / 2) + T.card < Multi.triangle k)
    (hw : n^(1000000*k+10) < (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2) ^ m p)^1000000) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^3900) ∧
      (∀ d ∈ T, F.coeff d = 0) ∧ (∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p →
        (shiftAt ![(p.1 : ℤ), (p.2 : ℤ)] F).coeff d = 0) ∧
      eval ![(n:ℤ),(j:ℤ)] F = 0 := by
  obtain ⟨F,hf,df,bf,ho,hz⟩ := weighted_exists hk hg ht
  exact ⟨F,hf,df,bf,ho,hz,weighted_root hn hj hjn hk hg (order_cost hk ht) hw df bf hz⟩

/-- Through degree ten the existing factor-height and elimination lemmas apply. -/
theorem weighted_decic_root_exists {n j k : ℕ} {S : Finset GridPt} {m : GridPt → ℕ}
    (hn : 2^500000000 ≤ n) (hj : 8 ≤ j) (hjn : j ≤ n)
    (hk : k ≤ 10) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    {T : Finset Exp2} (ht : (∑ p ∈ S, m p * (m p + 1) / 2) + T.card < Multi.triangle k)
    (hw : n^(1000000*k+10) < (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2) ^ m p)^1000000) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^3000) ∧
      (∀ d ∈ T, F.coeff d = 0) ∧ (∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p →
        (shiftAt ![(p.1 : ℤ), (p.2 : ℤ)] F).coeff d = 0) ∧
      eval ![(n:ℤ),(j:ℤ)] F = 0 := by
  have hk' : k ≤ 12 := hk.trans (by decide)
  obtain ⟨F,hf,df,bf,ho,hz⟩ := weighted_decic_exists hk hg ht
  have bf' (d) := (bf d).trans (Nat.pow_le_pow_right (by decide) (by decide : 3000 ≤ 3900))
  exact ⟨F,hf,df,bf,ho,hz,weighted_root hn hj hjn hk' hg (order_cost hk' ht) hw df bf' hz⟩

end Erdos699.Peaks.Eight.Quint
