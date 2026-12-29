module

public import Erdos699.EightEscapeRelation
import all Erdos699.EightQuintElimPower
import all Erdos699.EightQuintEscape

/-!
# A small standard polynomial cannot vanish at the quintic candidate

The univariate remainder vanishes by the size of the first coordinate.
A multiple of the quintic supported on standard monomials must be zero,
so primality forces both multipliers in the relation to be zero as well.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open Finset MvPolynomial

set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

namespace Escape

theorem standard_zero {F P : Biv} (off : ∀ d ∈ P.support, ¬MonomialOrder.degLex.degree F ≤ d)
    (hd : F ∣ P) : P = 0 := by
  by_contra hne
  apply off _ (MonomialOrder.degLex.degree_mem_support hne)
  obtain ⟨W, rfl⟩ := hd
  rw [MonomialOrder.degLex.degree_mul' hne]
  exact le_self_add

theorem no_relation {F G U V : Biv} (ha : Prime F) (hg : G ≠ 0)
    (off : ∀ d ∈ G.support, ¬MonomialOrder.degLex.degree F ≤ d)
    (hv : ∀ d ∈ V.support, ¬MonomialOrder.degLex.degree F ≤ d)
    (h : U * F + V * G = 0) : U = 0 ∧ V = 0 := by
  have hdvg : F ∣ V * G := by
    rw [eq_neg_of_add_eq_zero_right h]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  have hv₀ := standard_zero hv
    ((ha.dvd_or_dvd hdvg).resolve_right (fun hd => hg (standard_zero off hd)))
  rw [hv₀, zero_mul, add_zero] at h
  exact ⟨(mul_eq_zero.mp h).resolve_right ha.ne_zero, hv₀⟩

set_option exponentiation.threshold 100000000 in
private theorem escape_bound {a n : ℕ} (ha : 1 < a) (hn : a^100000000 ≤ n) : a^71000000 < n :=
  (Nat.pow_lt_pow_right ha (by decide : 71000000 < 100000000)).trans_le hn

theorem remainder_zero {n : ℕ} (hn : 2^100000000 ≤ n) (h : ℕ → ℤ)
    (hb : ∀ i ∈ range 37, (h i).natAbs ≤ 2^71000000)
    (hz : (∑ i ∈ range 37, h i * (n : ℤ)^i) = 0) : ∀ i ∈ range 37, h i = 0 := by
  have hlt := escape_bound (by decide : 1 < 2) hn
  exact power_escape_aux h (fun i hi => (hb i hi).trans_lt hlt) hz

end Escape

/-- At a large common candidate of the prime quintic and the marks, every
nonzero standard polynomial of degree at most seven and height at most
2^200000 has nonzero value. -/
theorem septic_escape {n j : ℕ} (hn : 2^100000000 ≤ n) {F G : Biv}
    (ha : Prime F) (sf : Small F) (he : F.totalDegree = 5)
    (hg : G ≠ 0) (sg : G.totalDegree ≤ 7) (bg : ∀ d, (G.coeff d).natAbs ≤ 2^200000)
    (off : ∀ d ∈ G.support, ¬MonomialOrder.degLex.degree F ≤ d)
    (hF : eval ![(n:ℤ),(j:ℤ)] F = 0) : eval ![(n:ℤ),(j:ℤ)] G ≠ 0 := by
  intro hG
  let m := MonomialOrder.degLex.degree F
  have hm : m 0 + m 1 = 5 := (lead_sum F).trans he
  obtain ⟨a,⟨i,hi,hne⟩,hb,hr⟩ := Escape.polynomial_relation sf sg bg hm
  have hh : (∑ k ∈ range 37, last a k * (n:ℤ)^k) = 0 := by
    have heval := congrArg (eval ![(n:ℤ),(j:ℤ)]) hr
    simpa only [Escape.remainder,map_add,map_sum,map_mul,map_pow,hF,hG,mul_zero,zero_add,
      eval_C,eval_X,Matrix.cons_val_zero,map_zero] using heval
  have h0 := Escape.remainder_zero hn (last a) hb hh
  have hz : Escape.remainder a = 0 := by
    apply sum_eq_zero
    intro k hk
    rw [h0 k hk,map_zero,zero_mul]
  rw [hz,add_zero] at hr
  have hv' (d : Exp2) (hd : d ∈ (multiplier (Escape.allowed 29 m) (second a)).support) :
      ¬m ≤ d := Escape.excludes hm (multiplier_support (Escape.allowed 29 m) (second a) hd)
  obtain ⟨hu,hv⟩ := Escape.no_relation ha hg off hv' hr
  apply hne
  rcases i with (d|d)|k
  · exact multiplier_zero hu (by simpa [Escape.basis] using hi : d ∈ indices 31)
  · exact multiplier_zero hv (by simpa [Escape.basis] using hi : d ∈ Escape.allowed 29 m)
  · exact h0 k (by simpa [Escape.basis] using hi)

end Erdos699.Peaks.Eight.Quint
