module

public import Erdos699.CubicMoments

/-!
# An obstruction using three moments of six integral points
-/

@[expose] public section
namespace Erdos699I3.SixNodes.Minor

private def lo (k : ℕ) : ℝ := if k = 0 then 18 else if k = 1 then -10 else 6
private def hi (k : ℕ) : ℝ := if k = 0 then 25 else if k = 1 then 10 else 9

private theorem narrow {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : 100*b ≤ 101*a) {k : ℕ} (hk : k ≤ 5) :
    100*b^k ≤ 107*a^k := by
  have hh := pow_le_pow_left₀ hb (show b ≤ (101/100)*a by linarith) k
  have ha' := pow_pos ha k
  interval_cases k <;> linarith only [hh,ha']

private theorem bands {b z f y u : ℝ} {k : ℕ} (hk : k ≤ 2)
    (hb : 0 < b) (hz : b ≤ z) (hw : 100*z ≤ 107*b)
    (hy : 0 < y) (hf : y ≤ f) (hf' : 100*f ≤ 101*y) (he : u*z = coeff k * f) :
    (lo k + 1/2)*y ≤ u*b ∧ u*b ≤ (hi k - 1/2)*y := by
  have h₁ := mul_le_mul_of_nonneg_left hz hy.le
  have h₂ := mul_le_mul_of_nonneg_left hw hy.le
  have h₃ := mul_le_mul_of_nonneg_right hf hb.le
  have h₄ := mul_le_mul_of_nonneg_right hf' hb.le
  have h₅ := mul_pos hy hb
  constructor
  · apply le_of_mul_le_mul_right _ (hb.trans_le hz)
    interval_cases k <;> norm_num [lo,coeff] at he ⊢ <;> linarith only [congrArg (fun t : ℝ => t*b) he,h₁,h₂,h₃,h₄,h₅]
  · apply le_of_mul_le_mul_right _ (hb.trans_le hz)
    interval_cases k <;> norm_num [hi,coeff] at he ⊢ <;> linarith only [congrArg (fun t : ℝ => t*b) he,h₁,h₂,h₃,h₄,h₅]

private theorem scaled {c X : Fin 6 → ℕ} {A N : ℝ} {S : ℕ}
    (hs : 0 < S) (hsep : ∀ i j, i < j → S+c i ≤ c j) (hA : 0 < A) (hN : 0 < N)
    (hc : StrictMono c) (h0 : 0 < nodes c 0)
    (hw : 100*nodes c 5 ≤ 101*nodes c 0)
    (hl : 2^64*nodes c 0^14 < A^6*(S:ℝ)^15*N^2)
    (hpos : ∀ i, nodes c i * N^2 ≤ 4 * nodes X i ^ 3)
    (herr : ∀ i, A^2 * (4 * nodes X i ^ 3 - nodes c i * N^2) ≤ 27 * nodes X i ^ 2)
    (k : ℕ) (hk : k ≤ 2) :
    lo k * curve N (nodes c 0) ≤ 729*moment c X k*nodes c 0^(5-k) ∧
    729*moment c X k*nodes c 0^(5-k) ≤ hi k * curve N (nodes c 0) := by
  let a := nodes c 0
  let d := nodes c 5
  let y := curve N a
  have hy0 : 0 ≤ y := curve_nonneg _ _ h0.le
  have hcy : 4*y^3=a*N^2 := cube _ _ h0.le
  have ha : 0 < a := h0
  have hy : 0 < y := by
    by_contra! h
    rw [le_antisymm h hy0] at hcy
    linarith only [hcy,mul_pos ha (pow_pos hN 2)]
  have had : a ≤ d := (mono_nodes hc).monotone (by decide)
  obtain ⟨t,ht,he⟩ := formula N (mono_nodes hc) h0 k hk
  have ht0 : 0 < t := ha.trans_le ht.1
  have ht1 : 100*t ≤ 101*a := (mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0:ℝ) ≤ 100)).trans hw
  have hf := cube N t ht0.le
  have hf1 : y ≤ curve N t := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (curve_nonneg _ _ ht0.le)
    linarith only [hf,hcy,mul_le_mul_of_nonneg_right (show a ≤ t from ht.1) (sq_nonneg N)]
  have hf2 : 100*curve N t ≤ 101*y := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    linarith only [hf,hcy,mul_le_mul_of_nonneg_right ht1 (sq_nonneg N),mul_pos ha (pow_pos hN 2)]
  obtain ⟨hu,hv⟩ := bands hk (pow_pos ha (5-k)) (pow_le_pow_left₀ ha.le ht.1 _)
    (narrow ha ht0.le ht1 (by omega)) hy hf1 hf2 he
  have hlarge : 2^20*a^5 < y*(A^2*(S:ℝ)^5) := by
    apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
    change 2^64*a^14 < _ at hl
    linarith only [mul_lt_mul_of_pos_left hl ha,
      congrArg (fun v : ℝ => v*(A^6*(S:ℝ)^15)) hcy, pow_pos ha 15]
  have hd : a^(5-k)*d^k ≤ d^5 := by
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le had (5-k))
      (pow_nonneg (ha.le.trans had) k)
    rwa [← pow_add, Nat.sub_add_cancel (by omega : k ≤ 5)] at hh
  have hd' : 100*d^5 ≤ 107*a^5 := narrow ha (ha.le.trans had) hw (by decide)
  have er := err hs hsep hA hN hc h0 hpos herr k
  have he' : 729*|moment c X k - ideal (nodes c) N k| * a^(5-k) ≤ y/2 := by
    apply le_of_mul_le_mul_right _ (show 0 < A^2*(S:ℝ)^5 by positivity)
    change _ ≤ 42*d^k at er
    linarith only [hlarge,hd,hd',mul_le_mul_of_nonneg_right er (pow_pos ha (5-k)).le, pow_pos ha 5]
  change lo k * y ≤ _ * a^(5-k) ∧ _ * a^(5-k) ≤ hi k * y
  constructor
  · linarith only [hu,he',mul_le_mul_of_nonneg_right (neg_le_abs (moment c X k - ideal (nodes c) N k)) (pow_pos ha (5-k)).le]
  · linarith only [hv,he',mul_le_mul_of_nonneg_right (le_abs_self (moment c X k - ideal (nodes c) N k)) (pow_pos ha (5-k)).le]

private theorem minor_bounds {x y z a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h0 : 18*b ≤ 729*x*a^5 ∧ 729*x*a^5 ≤ 25*b)
    (h1 : -(10*b) ≤ 729*y*a^4 ∧ 729*y*a^4 ≤ 10*b)
    (h2 : 6*b ≤ 729*z*a^3 ∧ 729*z*a^3 ≤ 9*b) :
    0 < x*z-y^2 ∧ (x*z-y^2)*a^8 < b^2 := by
  have h3 := mul_le_mul h0.1 h2.1 (by positivity) ((show 0 < 18*b by positivity).le.trans h0.1)
  have h4 := mul_le_mul h0.2 h2.2 ((show 0 < 6*b by positivity).le.trans h2.1) (by positivity)
  have h5 := mul_nonneg (sub_nonneg.mpr h1.1) (sub_nonneg.mpr h1.2)
  constructor
  · apply lt_of_mul_lt_mul_right _ (pow_pos ha 8).le
    linarith only [h3,h5,pow_pos hb 2]
  · linarith only [h4,sq_nonneg (729*y*a^4),pow_pos hb 2]

private theorem contradiction {a w y z N : ℝ} (ha : 0 < a) (hw : 0 ≤ w)
    (he : 4*y^3=a*N^2) (h : z*a^8 < y^2)
    (hb : 1 ≤ w^15*z) (hu : w^45*N^4 < a^22) : False := by
  have h1 : a^8 ≤ w^15*y^2 := by
    linarith only [mul_le_mul_of_nonneg_left h.le (pow_nonneg hw 15),
      mul_le_mul_of_nonneg_right hb (pow_pos ha 8).le]
  have h2 := pow_le_pow_left₀ (pow_pos ha 8).le h1 3
  have h3 := congrArg (fun t : ℝ => w^45*t^2) he
  linarith only [h2,h3,mul_lt_mul_of_pos_left hu (pow_pos ha 2),pow_pos ha 24]

/-- The three moments yield a nonzero integral determinant even when
the fifth divided difference alone is too large for the separation test. -/
theorem no_minor {A N S : ℕ} (C X : Fin 6 → ℕ) (hA : 1 ≤ A) (hN : 1 ≤ N)
    (hs : 0 < S) (hsep : ∀ i j, i < j → S + C i ≤ C j)
    (h0 : 1 ≤ C 0) (hmono : StrictMono C)
    (hw : 100*C 5 ≤ 101*C 0)
    (hl : 2^64 * C 0 ^ 14 < A ^ 6 * S ^ 15 * N ^ 2)
    (hu : (C 5 - C 0)^45 * N^4 < C 0 ^ 22)
    (hpos : ∀ i, C i * N^2 ≤ 4 * X i ^ 3)
    (herr : ∀ i, A^2 * (4 * X i ^ 3 - C i * N^2) ≤ 27 * X i ^ 2) : False := by
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < nodes C 0 := by unfold nodes; exact_mod_cast h0
  have hle := hmono.monotone (by decide : (0 : Fin 6) ≤ 5)
  have hp : ∀ i, nodes C i * (N : ℝ)^2 ≤ 4 * nodes X i ^ 3 := by
    intro i
    unfold nodes
    exact_mod_cast hpos i
  have he : ∀ i, (A:ℝ)^2 * (4 * nodes X i ^ 3 - nodes C i * (N:ℝ)^2) ≤ 27 * nodes X i ^ 2 := by
    intro i
    have h : (A : ℝ)^2 * ((↑(4 * X i ^ 3 - C i * N ^ 2 : ℕ)) : ℝ) ≤ 27 * (X i : ℝ)^2 := by
      exact_mod_cast herr i
    rw [Nat.cast_sub (hpos i)] at h
    push_cast at h
    exact h
  have h := scaled hs hsep ha hn hmono hc (by unfold nodes; exact_mod_cast hw)
    (by unfold nodes; exact_mod_cast hl) hp he
  have hy : 0 < curve N (nodes C 0) := by
    unfold curve
    positivity
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  norm_num [hi,lo] at h₀ h₁ h₂
  obtain ⟨hd,hd'⟩ := minor_bounds hc hy h₀ h₁ h₂
  have hz := separation (X := X) hmono hd
  apply contradiction hc (sub_nonneg.mpr ((mono_nodes hmono).monotone
    (by decide : (0:Fin 6) ≤ 5))) (cube _ _ hc.le) hd' hz
  unfold nodes
  have h' : (↑(C 5 - C 0 : ℕ) : ℝ)^45 * (N : ℝ)^4 < (C 0 : ℝ)^22 := by
    exact_mod_cast hu
  rwa [Nat.cast_sub hle] at h'

end Erdos699I3.SixNodes.Minor
