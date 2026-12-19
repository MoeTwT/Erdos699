module
public import Erdos699.CubicSixMinor
public import Erdos699.CubicFifthDifference

/-!
# Three fifth divided differences with a common set of nodes
-/

@[expose] public section
namespace Erdos699I3.SixNodes.Minor
open Finset

theorem cube (N t : ℝ) (ht : 0 ≤ t) : 4 * curve N t ^ 3 = t * N ^ 2 := by
  rw [curve, mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ N^2 / 4),
    ← Real.rpow_mul_natCast ht]
  norm_num
  ring

theorem curve_nonneg (N t : ℝ) (ht : 0 ≤ t) : 0 ≤ curve N t := by
  unfold curve
  positivity

private theorem step (c r t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => c * x ^ r) (c * r * t ^ (r - 1)) t := by
  rw [mul_assoc]
  exact (Real.hasDerivAt_rpow_const (.inl ht.ne')).const_mul _

private theorem point_bound {N t A X : ℝ} (hN : 0 < N) (ht : 0 < t) (hA : 0 < A)
    (hX : 0 ≤ X) (hpos : t * N^2 ≤ 4 * X^3)
    (herr : A^2 * (4 * X^3 - t * N^2) ≤ 27 * X^2) :
    A^2 * |X - curve N t| ≤ 7 := by
  have hY := curve_nonneg N t ht.le
  have hc := cube N t ht.le
  have hl : curve N t ≤ X := by
    by_contra! h
    linarith only [hc, hpos, pow_lt_pow_left₀ h hX (by decide : 3 ≠ 0)]
  have hx : 0 < X := by
    by_contra! h
    have hx0 := le_antisymm h hX
    rw [hx0, zero_pow (by decide : 3 ≠ 0), mul_zero] at hpos
    exact hpos.not_gt (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 4 * X^2)
  rw [← hc] at herr
  have hh := mul_nonneg (show 0 ≤ A^2 by positivity)
    (mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ curve N t * X + curve N t ^ 2 by positivity))
  linarith only [hh, herr, sq_nonneg X]

def coeff (k : ℕ) : ℝ := if k = 0 then 22 else if k = 1 then -8 else 7

noncomputable def ideal (x : Fin 6 → ℝ) (N : ℝ) (k : ℕ) :=
  dd x (fun i => curve N (x i) * x i ^ k)

theorem formula {x : Fin 6 → ℝ} (N : ℝ) (hs : StrictMono x) (hx : 0 < x 0)
    (k : ℕ) (hk : k ≤ 2) : ∃ t ∈ Set.Icc (x 0) (x 5),
    729 * ideal x N k * t^(5-k) = coeff k * curve N t := by
  let r := (N ^ 2 / 4) ^ (1/3 : ℝ)
  let b := (1/3:ℝ)+k
  have hp : ∀ t ∈ Set.Icc (x 0) (x 5), 0 < t := fun _ ht => hx.trans_le ht.1
  have hf (t : ℝ) (ht : 0<t) : curve N t*t^k=r*t^b := by
    unfold curve r b
    rw [Real.rpow_add ht,Real.rpow_natCast,mul_assoc]
  obtain ⟨t, ht, he⟩ := intermediate x hs (fun t => r*t^b)
    (fun t => r*b*t^(b-1))
    (fun t => r*b*(b-1)*t^(b-1-1))
    (fun t => r*b*(b-1)*(b-1-1)*t^(b-1-1-1))
    (fun t => r*b*(b-1)*(b-1-1)*(b-1-1-1)*t^(b-1-1-1-1))
    (fun t => r*b*(b-1)*(b-1-1)*(b-1-1-1)*(b-1-1-1-1)*t^(b-1-1-1-1-1))
    (fun t h => step r _ _ (hp t h)) (fun t h => step _ _ _ (hp t h))
    (fun t h => step _ _ _ (hp t h)) (fun t h => step _ _ _ (hp t h))
    (fun t h => step _ _ _ (hp t h))
  refine ⟨t,ht,?_⟩
  have ht0 := hp t ht
  have hq : ideal x N k = dd x (fun i => r*x i^b) :=
    congrArg (dd x) (funext fun i => hf _ (hx.trans_le (hs.monotone (by omega))))
  rw [← hq,show b-1-1-1-1-1=b-↑(5:ℕ) by norm_num;ring, Real.rpow_sub_natCast ht0.ne'] at he
  have hv := congrArg (fun z : ℝ => z*t^5) he
  rw [mul_assoc,div_mul_cancel₀ _ (by positivity : t^5 ≠ 0)] at hv
  apply mul_right_cancel₀ (pow_ne_zero k ht0.ne')
  rw [mul_assoc (729 * _),← pow_add,Nat.sub_add_cancel (by omega : k ≤ 5),
    mul_assoc (coeff _),hf _ ht0]
  have hco : 729*(b*(b-1)*(b-1-1)*(b-1-1-1)*(b-1-1-1-1))=120*coeff k := by
    unfold b coeff
    interval_cases k <;> norm_num
  linear_combination -729/120*hv + r*t^b/120*hco

theorem err {c X : Fin 6 → ℕ} {A N : ℝ} {S : ℕ}
    (hs : 0 < S) (hsep : ∀ i j, i < j → S+c i ≤ c j) (hA : 0 < A) (hN : 0 < N)
    (hc : StrictMono c) (h0 : 0 < nodes c 0)
    (hpos : ∀ i, nodes c i * N^2 ≤ 4 * nodes X i ^ 3)
    (herr : ∀ i, A^2 * (4 * nodes X i ^ 3 - nodes c i * N^2) ≤ 27 * nodes X i ^ 2)
    (k : ℕ) :
    (A^2 * (S:ℝ)^5) * |moment c X k - ideal (nodes c) N k| ≤ 42 * nodes c 5 ^ k := by
  have h (i : Fin 6) : A^2 * |nodes X i - curve N (nodes c i)| ≤ 7 :=
    point_bound hN (h0.trans_le ((mono_nodes hc).monotone (by omega : (0 : Fin 6) ≤ i))) hA
      (by unfold nodes; positivity) (hpos i) (herr i)
  have hx := mono_nodes hc
  have hx0 (i : Fin 6) : 0 < nodes c i := h0.trans_le (hx.monotone (by omega))
  unfold moment ideal dd
  rw [← sum_sub_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity))
  rw [mul_sum]
  have hcnt : (∑ _i : Fin 6, (7:ℝ)*nodes c 5^k) = 42*nodes c 5^k := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    ring
  rw [← hcnt]
  apply sum_le_sum
  intro i _
  rw [← sub_div,← sub_mul,abs_div,abs_mul,abs_of_pos (pow_pos (hx0 i) k),← mul_div_assoc]
  have hb := den_bound hsep i
  apply (div_le_iff₀ (lt_of_lt_of_le (by positivity : (0:ℝ)<(S:ℝ)^5) hb)).mpr
  have hi := mul_le_mul (h i) (pow_le_pow_left₀ (hx0 i).le
    (hx.monotone (by omega : i ≤ (5:Fin 6))) k) (by have := hx0 i; positivity) (by norm_num)
  have h5 := hx0 5
  linarith only [mul_le_mul hi hb (by positivity) (by positivity)]

end Erdos699I3.SixNodes.Minor
