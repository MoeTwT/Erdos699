module

public import Erdos699.CubicInterpolation

/-!
# No five integer points in a short interval near the scaled cube root

At a fixed N a cubic counterexample supplies an integer X within 7/A^2
of (C N²/4)^(1/3). The fourth derivative is large enough to survive the
rounding errors but too small to give a nonzero integer after clearing
the ten spacings in the divided difference.
-/

@[expose] public section
namespace Erdos699I3
namespace Interpolation
open Finset
noncomputable section

def curve (N t : ℝ) : ℝ := (N^2 / 4) ^ (1/3 : ℝ) * t ^ (1/3 : ℝ)

private theorem cube (N t : ℝ) (ht : 0 ≤ t) : 4 * curve N t ^ 3 = t * N ^ 2 := by
  rw [curve, mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ N^2 / 4),
    ← Real.rpow_mul_natCast ht]
  norm_num
  ring

private theorem curve_nonneg (N t : ℝ) (ht : 0 ≤ t) : 0 ≤ curve N t := by
  unfold curve
  positivity

private theorem step (c r t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => c * x ^ r) (c * r * t ^ (r - 1)) t := by
  rw [mul_assoc]
  exact (Real.hasDerivAt_rpow_const (.inl ht.ne')).const_mul _

private theorem dd_formula {x : Fin 5 → ℝ} (N : ℝ) (hs : StrictMono x) (hx : 0 < x 0) :
    ∃ t ∈ Set.Icc (x 0) (x 4),
      243 * |dd x (fun i => curve N (x i))| * t ^ 4 = 10 * curve N t := by
  let r := (N ^ 2 / 4) ^ (1/3 : ℝ)
  have hp : ∀ t ∈ Set.Icc (x 0) (x 4), 0 < t := fun _ ht => hx.trans_le ht.1
  obtain ⟨t, ht, he⟩ := intermediate x hs (curve N)
    (fun t => r * (1/3) * t ^ (1/3 - 1 : ℝ))
    (fun t => r * (1/3) * (1/3-1) * t ^ (1/3 - 1 - 1 : ℝ))
    (fun t => r * (1/3) * (1/3-1) * (1/3-1-1) * t ^ (1/3 - 1 - 1 - 1 : ℝ))
    (fun t => r * (1/3) * (1/3-1) * (1/3-1-1) * (1/3-1-1-1) * t ^ (1/3-1-1-1-1 : ℝ))
    (fun t h => step r _ _ (hp t h))
    (fun t h => step _ _ _ (hp t h))
    (fun t h => step _ _ _ (hp t h))
    (fun t h => step _ _ _ (hp t h))
  refine ⟨t, ht, ?_⟩
  have ht0 := hp t ht
  rw [show (1/3-1-1-1-1 : ℝ) = 1/3 - ↑(4 : ℕ) by norm_num,
    Real.rpow_sub_natCast ht0.ne'] at he
  have hid : 243 * dd x (fun i => curve N (x i)) * t ^ 4 = -10 * curve N t := by
    have hv := congrArg (fun z : ℝ => z * t ^ 4) he
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity : t ^ 4 ≠ 0)] at hv
    change _ = -10 * (r * t ^ (1/3 : ℝ))
    linarith only [hv]
  have hh := congrArg abs hid
  simpa only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 243),
    abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_of_pos (by positivity : 0 < t^4),
    abs_of_nonneg (curve_nonneg N t ht0.le)] using hh

/-- An integer-scaled comparison avoiding fractional powers in the result. -/
theorem dd_bounds {x : Fin 5 → ℝ} {N : ℝ} (hN : 0 < N)
    (hs : StrictMono x) (hx : 0 < x 0) :
    let d := |dd x (fun i => curve N (x i))|
    N^2 < 2^18 * d^3 * (x 4)^11 ∧ d^3 * (x 0)^11 < N^2 := by
  let d := |dd x (fun i => curve N (x i))|
  change N^2 < 2^18 * d^3 * (x 4)^11 ∧ d^3 * (x 0)^11 < N^2
  obtain ⟨t, ⟨hl,hu⟩, he⟩ := dd_formula N hs hx
  have ht := hx.trans_le hl
  have heq : 4 * 243^3 * d^3 * t^11 = 10^3 * N^2 := by
    apply mul_right_cancel₀ ht.ne'
    have h := congrArg (fun a : ℝ => a ^ 3) he
    rw [mul_pow 10] at h
    unfold d
    linarith only [h, cube N t ht.le]
  have hd : 0 ≤ d^3 := by dsimp [d]; positivity
  have hn : 0 < N^2 := by positivity
  constructor
  · linarith only [heq, hn, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hu 11) hd]
  · linarith only [heq, hn, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hl 11) hd]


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

private theorem dd_error {c X : Fin 5 → ℕ} {A N : ℝ} (hA : 0 < A) (hN : 0 < N)
    (hc : StrictMono c) (h0 : 0 < nodes c 0)
    (hpos : ∀ i, nodes c i * N^2 ≤ 4 * nodes X i ^ 3)
    (herr : ∀ i, A^2 * (4 * nodes X i ^ 3 - nodes c i * N^2) ≤ 27 * nodes X i ^ 2) :
    A^2 * |dd (nodes c) (nodes X) - dd (nodes c) (fun i => curve N (nodes c i))| ≤ 35 := by
  have h (i : Fin 5) : A^2 * |nodes X i - curve N (nodes c i)| ≤ 7 :=
    point_bound hN (h0.trans_le ((mono_nodes hc).monotone (by omega : (0 : Fin 5) ≤ i))) hA
      (by unfold nodes; positivity) (hpos i) (herr i)
  unfold dd
  rw [← sum_sub_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity))
  rw [mul_sum]
  have hcnt : (∑ _i : Fin 5, (7 : ℝ)) = 35 := by norm_num
  rw [← hcnt]
  apply sum_le_sum
  intro i _
  rw [← sub_div, abs_div, ← mul_div_assoc]
  have hb := den_bound hc i
  apply (div_le_iff₀ (by linarith only [hb] : 0 < |den (nodes c) i|)).mpr
  linarith only [h i, hb]

private theorem contradiction_bounds {d D A B L U N : ℝ} (hA : 0 < A)
    (hL : 0 < L) (hU : 0 < U) (hd : 0 ≤ d)
    (hl : 2^60 * U^11 < A^6 * N^2)
    (hu : 2^15 * B^30 * N^2 < L^11)
    (h1 : N^2 < 2^18 * d^3 * U^11) (h2 : d^3 * L^11 < N^2)
    (herr : A^2 * |D| ≤ 35) (hs : d ≤ |D| ∨ 1 ≤ B^10 * (d + |D|)) : False := by
  have hbig : 35 < A^2 * d := by
    apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ U^11 by positivity)
    linarith only [hl, mul_lt_mul_of_pos_left h1 (show 0 < A^6 by positivity),
      show 0 < U ^ 11 by positivity]
  have herr' : |D| < d := lt_of_mul_lt_mul_left (herr.trans_lt hbig) (by positivity)
  have hsmall : B^10 * (2 * d) < 1 := by
    apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ L^11 by positivity)
    linarith only [hu, mul_le_mul_of_nonneg_left h2.le
      (show 0 ≤ B^30 by positivity), show 0 < L^11 by positivity]
  rcases hs with hs | hs
  · exact herr'.not_ge hs
  · exact hsmall.not_ge (hs.trans (mul_le_mul_of_nonneg_left
      (by linarith only [herr'] : d + |D| ≤ 2*d) (by positivity)))

end
end Interpolation

open Interpolation in
/-- No five integer points can meet the short-interval and approximation
conditions at the same reduced row N. -/
theorem i3_no_five_scaled {A N : ℕ} (C X : Fin 5 → ℕ) (hA : 1 ≤ A) (hN : 1 ≤ N)
    (h0 : 1 ≤ C 0) (hmono : StrictMono C)
    (hl : 2^60 * C 4 ^ 11 < A ^ 6 * N ^ 2)
    (hu : 2^15 * (C 4 - C 0)^30 * N^2 < C 0 ^ 11)
    (hpos : ∀ i, C i * N^2 ≤ 4 * X i ^ 3)
    (herr : ∀ i, A^2 * (4 * X i ^ 3 - C i * N^2) ≤ 27 * X i ^ 2) : False := by
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < nodes C 0 := by unfold nodes; exact_mod_cast h0
  have hc4 : 0 < nodes C 4 := hc.trans_le ((mono_nodes hmono).monotone (by decide))
  have hle := hmono.monotone (by decide : (0 : Fin 5) ≤ 4)
  let y := dd (nodes C) (nodes X)
  let z := dd (nodes C) (fun i => curve N (nodes C i))
  have hp : ∀ i, nodes C i * (N : ℝ)^2 ≤ 4 * nodes X i ^ 3 := by
    intro i
    unfold nodes
    exact_mod_cast hpos i
  have he : (A : ℝ)^2 * |y - z| ≤ 35 := by
    apply Interpolation.dd_error ha hn hmono hc hp
    intro i
    have h : (A : ℝ)^2 * ((↑(4 * X i ^ 3 - C i * N ^ 2 : ℕ)) : ℝ) ≤ 27 * (X i : ℝ)^2 := by
      exact_mod_cast herr i
    rw [Nat.cast_sub (hpos i)] at h
    push_cast at h
    exact h
  obtain ⟨h1, h2⟩ := dd_bounds hn (mono_nodes hmono) hc
  apply Interpolation.contradiction_bounds ha hc hc4 (abs_nonneg z) _ _ h1 h2 he
  · by_cases hy : y = 0
    · left
      rw [hy, zero_sub, abs_neg]
    · right
      have hs : 1 ≤ (nodes C 4 - nodes C 0)^10 * |y| := separation hmono X hy
      apply hs.trans
      exact mul_le_mul_of_nonneg_left
        (by simpa only [add_sub_cancel] using abs_add_le z (y-z)) (by positivity)
  · unfold nodes
    exact_mod_cast hl
  · unfold nodes
    have h : (2 : ℝ)^15 * (↑(C 4 - C 0 : ℕ) : ℝ)^30 * (N : ℝ)^2 < (C 0 : ℝ)^11 := by
      exact_mod_cast hu
    rwa [Nat.cast_sub hle] at h

open Interpolation in
/-- No five integer points can meet the short-interval and approximation
conditions at the same reduced row N. -/
theorem i3_no_five {A N : ℕ} (C X : Fin 5 → ℕ) (hA : 1 ≤ A) (hN : 1 ≤ N)
    (h0 : 1 ≤ C 0) (hmono : StrictMono C)
    (hl : 2^60 * C 4 ^ 11 < A ^ 42 * N ^ 2)
    (hu : 2^15 * (C 4 - C 0)^30 * N^2 < C 0 ^ 11)
    (hpos : ∀ i, C i * N^2 ≤ 4 * X i ^ 3)
    (herr : ∀ i, A^14 * (4 * X i ^ 3 - C i * N^2) ≤ 27 * X i ^ 2) : False := by
  apply i3_no_five_scaled (A := A^7) (N := N) C X (one_le_pow₀ hA) hN h0 hmono _ hu hpos
  · simpa only [← pow_mul,show 7*2=14 by rfl] using herr
  · simpa only [← pow_mul,show 7*6=42 by rfl] using hl

end Erdos699I3
