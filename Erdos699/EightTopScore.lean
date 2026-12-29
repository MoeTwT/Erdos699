module

public import Erdos699.EightTopIntegral
public import Erdos699.EightTopCheck
public import Erdos699.EightThirteenCaps
public import Erdos699.EightWeightedCharge
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.ClearExcept

/-! # A weighted score bound from a pair of modular curves

The overlap and coefficient costs enter separately. The specialization to
one thousand total multiplicities uses 1827 millionths above the degree.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.TopPair
open Finset MvPolynomial JetCover
set_option Elab.async false
set_option exponentiation.threshold 1100000000
set_option maxHeartbeats 1900000

private theorem absorb {a b w n k g L : ℕ}
    (ha : 0 < a) (hn : a^1100000000 ≤ n) (hw : w ≤ a^b) (hb : b ≤ 1100*L)
    (hd : g ≤ w*n^k) : g^1000000 ≤ n^(1000000*k+L) := by
  have hw' : w^1000000 ≤ n^L := by
    refine (Nat.pow_le_pow_left hw _).trans (le_trans ?_ (Nat.pow_le_pow_left hn L))
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right ha (by omega)
  apply (Nat.pow_le_pow_left hd _).trans
  rw [mul_pow, Nat.mul_comm 1000000, pow_add, pow_mul, Nat.mul_comm]
  exact Nat.mul_le_mul (le_refl _) hw'

variable {n j k p : ℕ}

theorem score_le_bits {S : Finset GridPt} {m : GridPt → ℕ} {F : Biv} {H L : ℕ}
    (hj : 8 ≤ j) (hjn : j ≤ n) (hn : 2^1100000000 ≤ n) (hk : k ≤ 100)
    (hg : ∀ q ∈ S, q.1 < 8 ∧ q.2 < 8)
    (hl : 9 * (∑ q ∈ S, m q) + (13+H) ≤ 1100*L)
    (df : F.totalDegree ≤ k) (bf : ∀ e, (F.coeff e).natAbs ≤ 2^H)
    (hnz : eval ![(n:ℤ),(j:ℤ)] F ≠ 0)
    (hz : ∀ q ∈ S, ∀ d : Exp2, d 0 + d 1 < m q →
      (shiftAt ![(q.1 : ℤ),(q.2 : ℤ)] F).coeff d = 0) :
    (∑ q ∈ S, m q * TwentyThree.score n j q) ≤ 1000000*k + L := by
  have hn8 := hj.trans hjn
  have hn1 : 1 < n := (show 1 < 8 by decide).trans_le hn8
  have hc : (indices k).card ≤ 2^13 := by
    rw [Multi.size, Multi.triangle]
    exact (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hk 1)
      (Nat.add_le_add_right hk 2))).trans (by decide)
  have hv := grid_value df bf hc (Nat.zero_lt_of_lt hn1) hjn
  have hd := weighted_grid_overlap (m := m) hn8 hj hg (fun q hq =>
    eval_dvd_jet ((hg q hq).1.le.trans hn8) ((hg q hq).2.le.trans hj) (hz q hq))
  have hl' : 420^(∑ q ∈ S, m q) * 2^(13+H) ≤ 2^(9*(∑ q ∈ S, m q)+(13+H)) := by
    rw [pow_add 2 (9*(∑ q ∈ S, m q)), pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  by_contra! h
  apply (Nat.pow_lt_pow_right hn1 h).not_ge
  refine le_trans (b := (∏ q ∈ S, Nat.gcd (n-q.1) (j-q.2) ^ m q)^1000000) ?_
    (absorb (by decide : 0 < 2) hn hl' hl ?_)
  · rw [← prod_pow_eq_pow_sum, ← prod_pow]
    refine prod_le_prod fun q hq => ?_
    have hpos : 0 < Nat.gcd (n-q.1) (j-q.2) :=
      Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt ((hg q hq).1.trans_le hn8))
    rw [← pow_mul, Nat.mul_comm (m q) 1000000, pow_mul _ 1000000, Nat.mul_comm (m q), pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self n (pow_pos hpos _).ne') _
  rw [Nat.mul_assoc]
  exact (Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) (Int.natAbs_pos.mpr hnz)) hd).trans
    (Nat.mul_le_mul_left _ hv)

variable {ι : Type} [Fintype ι] [Fact p.Prime]

theorem score_cap (hp : p ≤ 2^20) (hk : 0 < k) (hu : k ≤ 100)
    (hj : 8 ≤ j) (hjn : j ≤ n) (hn : 2^1100000000 ≤ n)
    (a : ι → Fin 2 → ℕ) (m : ι → ℕ) (ha : ∀ i z, a i z ≤ 7)
    (hi : Function.Injective a) (ht : (∑ i, m i) ≤ 1000)
    (hs : Interpolates (fun i z => (a i z : ZMod p)) m (k+1))
    {f g : Plane (ZMod p)} (hf : f ∈ space (ZMod p) (k+1))
    (hm : ∀ i, f ∈ pointIdeal (fun z => (a i z : ZMod p)) ^ m i)
    (hg : g ∈ space (ZMod p) (k+1))
    (hm' : ∀ i, g ∈ pointIdeal (fun z => (a i z : ZMod p)) ^ m i)
    (hpair : PrimePair (highest k f) (highest k g)) :
    (∑ i, m i * TwentyThree.score n j (a i 0, a i 1)) ≤ 1000000*k + 1827 := by
  classical
  obtain ⟨F,df,bf,hnz,hz⟩ := exists_nonzero hp hk hu hjn hn a m ha hs hf hm hg hm' hpair
  let pt (i : ι) : GridPt := (a i 0, a i 1)
  have ht' : Function.Injective pt := by
    intro i l e
    have h₀ : a i 0 = a l 0 := congrArg Prod.fst e
    have h₁ : a i 1 = a l 1 := congrArg Prod.snd e
    apply hi
    funext z
    fin_cases z
    · exact h₀
    exact h₁
  let S := univ.image pt
  let w : GridPt → ℕ := Function.extend pt m (fun _ => 0)
  have hw (i : ι) : w (pt i) = m i := ht'.extend_apply _ _ _
  have he : (∑ q ∈ S, w q * TwentyThree.score n j q) =
      ∑ i, m i * TwentyThree.score n j (a i 0, a i 1) := by
    rw [show S = univ.image pt from rfl, sum_image ht'.injOn]
    simp only [hw]
    rfl
  rw [← he]
  refine score_le_bits hj hjn hn hu ?_ ?_ df bf hnz ?_
  · intro q hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hq
    exact ⟨Nat.lt_succ_of_le (ha i 0), Nat.lt_succ_of_le (ha i 1)⟩
  · rw [show S = univ.image pt from rfl, sum_image ht'.injOn]
    simp only [hw]
    clear * - ht
    omega
  intro q hq
  obtain ⟨i, _, rfl⟩ := mem_image.mp hq
  rw [hw]
  have hp' : ![((pt i).1 : ℤ),((pt i).2 : ℤ)] = (fun z => (a i z : ℤ)) := by
    funext z
    fin_cases z <;> rfl
  rw [hp']
  exact hz i

end Erdos699.Peaks.Eight.Quint.TopPair
