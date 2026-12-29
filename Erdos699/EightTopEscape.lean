module

public import Erdos699.EightTopLeading
public import Erdos699.EightContactBox

/-! # Two small curves with coprime highest parts cannot share a large zero

Use the shifted highest coefficients to cancel all terms of maximal degree
except the pure power of the first coordinate. A bounded integer relation
preserves a strict size advantage over the lower degree part. -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.TopPair
open Finset MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {k n j H r : ℕ} {F G : Biv}

private theorem column_bound
    (bf : ∀ e, (F.coeff e).natAbs ≤ 2^H) (bg : ∀ e, (G.coeff e).natAbs ≤ 2^H)
    (i : Side k) (d : Exp2) : ((column F G i).coeff d).natAbs ≤ 2^H := by
  have h {P : Biv} (bp : ∀ e, (P.coeff e).natAbs ≤ 2^H) (a : Fin k) :
      ((shift P a).coeff d).natAbs ≤ 2^H := by
    rw [shift, coeff_monomial_mul']
    split
    · rw [one_mul]
      exact bp _
    exact Nat.zero_le _
  cases i with
  | inl i => exact h bf i
  | inr i => exact h bg i

private theorem column_degree (df : F.totalDegree ≤ k) (dg : G.totalDegree ≤ k)
    (i : Side k) : (column F G i).totalDegree ≤ 2*k-1 := by
  have h {P : Biv} (dp : P.totalDegree ≤ k) (a : Fin k) : (shift P a).totalDegree ≤ 2*k-1 := by
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_monomial _ one_ne_zero, exp_sum, expPair_zero, expPair_one]
    omega
  cases i with
  | inl i => exact h df i
  | inr i => exact h dg i

private theorem column_vanish (zf : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (zg : eval ![(n:ℤ),(j:ℤ)] G = 0) (i : Side k) :
    eval ![(n:ℤ),(j:ℤ)] (column F G i) = 0 := by
  cases i <;> simp [column, shift, zf, zg]

private theorem card_side : Fintype.card (Side k) = 2*k := by
  rw [Fintype.card_sum, Fintype.card_fin, two_mul]

theorem no_common_of_bits {p : ℕ} [Fact p.Prime] {f g : Fin (k+1) → ZMod p}
    (hk : 0 < k) (hk' : k ≤ 128) (hj : j ≤ n)
    (hr : (r+H+9)*(2*k-1) < r*(2*k)) (hn : 2^(16+(9+(r+H))) < n)
    (df : F.totalDegree ≤ k) (dg : G.totalDegree ≤ k)
    (bf : ∀ e, (F.coeff e).natAbs ≤ 2^H) (bg : ∀ e, (G.coeff e).natAbs ≤ 2^H)
    (hf : ∀ i : Fin (k+1), (F.coeff (expPair (k-i.val) i.val) : ZMod p) = f i)
    (hg : ∀ i : Fin (k+1), (G.coeff (expPair (k-i.val) i.val) : ZMod p) = g i)
    (hp : PrimePair f g) (zf : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (zg : eval ![(n:ℤ),(j:ℤ)] G = 0) : False := by
  have hs : (univ : Finset (Side k)).card < 2^9 := by rw [card_univ, card_side]; omega
  obtain ⟨a, ⟨w, _, hnz⟩, ha, hh⟩ := bounded_dependence univ (range (2*k-1))
    (r:=r) (H:=H) (b:=9) hs (by rw [card_univ, card_side, card_range]; exact hr)
    (fun i : Side k => fun l => (column F G i).coeff (top (2*k-1) (l+1)))
    (fun i _ _ _ => column_bound bf bg i _)
  let P : Biv := ∑ i : Side k, C (a i) * column F G i
  have coef (d : Exp2) : P.coeff d = ∑ i, a i * (column F G i).coeff d := by
    simp only [P, coeff_sum, coeff_C_mul]
  have dp : P.totalDegree ≤ 2*k-1 := by
    refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact column_degree df dg _
  have bp (d : Exp2) : (P.coeff d).natAbs ≤ 2^(9+(r+H)) := by
    rw [coef, pow_add, pow_add]
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Side k, 2^r * 2^H := by
        apply sum_le_sum
        intro i hi
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (ha i hi) (column_bound bf bg i d)
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hs.le
  have zp : eval ![(n:ℤ),(j:ℤ)] P = 0 := by
    rw [show P = ∑ i : Side k, C (a i) * column F G i from rfl, map_sum]
    apply sum_eq_zero
    intro i _
    rw [map_mul, column_vanish zf zg, mul_zero]
  have ho : P.coeff (top (2*k-1) 0) = 0 := by
    apply leading_zero hj hn (by omega) (by omega) dp bp _ zp
    intro i hi
    rw [coef]
    exact hh i hi
  apply hnz
  apply column_independent hk hf hg hp a _ w
  rintro (_|l) hl
  · exact (coef _).symm.trans ho
  exact hh l (by rw [mem_range]; omega)

private theorem room (hk : 0 < k) (hk' : k ≤ 128) :
    (520000000+2000000+9)*(2*k-1) < 520000000*(2*k) := by omega

set_option exponentiation.threshold 1100000000

private theorem height_lt {a n : ℕ} (ha : 1 < a) (hn : a^1100000000 ≤ n) :
    a^(16+(9+(520000000+2000000))) < n :=
  (Nat.pow_lt_pow_right ha (by decide : 16+(9+(520000000+2000000)) < 1100000000)).trans_le hn

theorem no_common {p : ℕ} [Fact p.Prime] {f g : Fin (k+1) → ZMod p}
    (hk : 0 < k) (hk' : k ≤ 128) (hj : j ≤ n) (hn : 2^1100000000 ≤ n)
    (df : F.totalDegree ≤ k) (dg : G.totalDegree ≤ k)
    (bf : ∀ e, (F.coeff e).natAbs ≤ 2^2000000) (bg : ∀ e, (G.coeff e).natAbs ≤ 2^2000000)
    (hf : ∀ i : Fin (k+1), (F.coeff (expPair (k-i.val) i.val) : ZMod p) = f i)
    (hg : ∀ i : Fin (k+1), (G.coeff (expPair (k-i.val) i.val) : ZMod p) = g i)
    (hp : PrimePair f g) (zf : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (zg : eval ![(n:ℤ),(j:ℤ)] G = 0) : False := by
  exact no_common_of_bits hk hk' hj (room hk hk')
    (height_lt (by decide : 1 < 2) hn)
    df dg bf bg hf hg hp zf zg

end Erdos699.Peaks.Eight.Quint.TopPair
