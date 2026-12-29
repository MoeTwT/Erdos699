module

public import Erdos699.EightQuintRelation
public import Erdos699.EightQuintElimPower

/-!
# Two independent small quintics cannot share a sufficiently large root

A bounded integral relation gives a polynomial in X that vanishes at
the first coordinate. Its small coefficients force it to be zero.
The support restriction on the second multiplier then rules out the
remaining relation between the quintics.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open Finset MvPolynomial

set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

private theorem multiplier_zero {T : Finset Exp2} {a : Exp2 → ℤ}
    (hz : multiplier T a = 0) {d : Exp2} (hd : d ∈ T) : a d = 0 := by
  have h := coeff_multiplier T a d
  rw [hz,ite_eq_left hd] at h
  exact h.symm

theorem quintic_escape {n j : ℕ} (hn : 2^100000000 ≤ n) {F G A : Biv}
    (hf : F ≠ 0) (hg : G ≠ 0) (sf : Small F) (sg : Small G)
    (hi : ∃ d, F.coeff d ≠ 0 ∧ G.coeff d = 0)
    (ha : Prime A) (hd : A ∣ F) (he : A.totalDegree = 5)
    (hF : eval ![(n:ℤ),(j:ℤ)] F = 0) (hG : eval ![(n:ℤ),(j:ℤ)] G = 0) : False := by
  let m := MonomialOrder.degLex.degree A
  have hm : m 0 + m 1 = 5 := (lead_sum A).trans he
  obtain ⟨a,⟨i,hi',hne⟩,hb,hr⟩ := polynomial_relation sf sg hm
  have hh : (∑ k ∈ range 26, last a k * (n:ℤ)^k) = 0 := by
    have heval := congrArg (eval ![(n:ℤ),(j:ℤ)]) hr
    simpa only [remainder,map_add,map_sum,map_mul,map_pow,hF,hG,mul_zero,zero_add,
      eval_C,eval_X,Matrix.cons_val_zero,map_zero] using heval
  have h0 := power_escape hn (last a) hb hh
  have hz : remainder a = 0 := by
    apply sum_eq_zero
    intro k hk
    rw [h0 k hk,map_zero,zero_mul]
  rw [hz,add_zero] at hr
  have off (d : Exp2) (hd' : d ∈ (multiplier (allowed m) (second a)).support) : ¬m ≤ d := by
    apply excludes hm
    exact multiplier_support (allowed m) (second a) hd'
  obtain ⟨hu,hv⟩ := no_relation hf hg sf sg hi ha hd he off hr
  apply hne
  rcases i with (d|d)|k
  · exact multiplier_zero hu (by simpa [basis] using hi' : d ∈ indices 20)
  · exact multiplier_zero hv (by simpa [basis] using hi' : d ∈ allowed m)
  · exact h0 k (by simpa [basis] using hi')

end Erdos699.Peaks.Eight.Quint
