module

public import Mathlib

/-!
# Five applications of Rolle's theorem on six integer nodes

The fifth divided difference is the fifth derivative at an intermediate
point divided by 120. The product of the fifteen pairwise differences clears
every denominator, including when the spacings are unequal.
-/

@[expose] public section
namespace Erdos699I3.SixNodes
open Finset Polynomial

def den (x : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  ∏ j ∈ univ.erase i, (x i - x j)

noncomputable def dd (x y : Fin 6 → ℝ) : ℝ := ∑ i, y i / den x i

private theorem advance {a b : ℝ} {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hs : StrictMono x) (hr : ∀ i, x i ∈ Set.Icc a b)
    (f g : ℝ → ℝ) (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (g t) t)
    (hz : ∀ i, f (x i) = 0) :
    ∃ y : Fin n → ℝ, StrictMono y ∧ (∀ i, y i ∈ Set.Icc a b) ∧ ∀ i, g (y i) = 0 := by
  have h (i : Fin n) : ∃ t ∈ Set.Ioo (x i.castSucc) (x i.succ), g t = 0 := by
    have ht : x i.castSucc < x i.succ := hs Fin.castSucc_lt_succ
    have hsub : Set.Icc (x i.castSucc) (x i.succ) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (hr _).1 (hr _).2
    exact exists_hasDerivAt_eq_zero ht
      (fun t h => (hf t (hsub h)).continuousAt.continuousWithinAt)
      ((hz _).trans (hz _).symm)
      (fun t hh => hf t (hsub (Set.Ioo_subset_Icc_self hh)))
  choose y hy hgy using h
  refine ⟨y, ?_, ?_, hgy⟩
  · intro i j hij
    have hle : i.succ ≤ j.castSucc := show i.val + 1 ≤ j.val from hij
    exact (hy i).2.trans_le ((hs.monotone hle).trans (hy j).1.le)
  · intro i
    exact ⟨(hr _).1.trans (hy i).1.le, (hy i).2.le.trans (hr _).2⟩

/-- Fifth divided difference with arbitrarily spaced nodes. -/
theorem intermediate (x : Fin 6 → ℝ) (hs : StrictMono x)
    (f g h k l m : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Icc (x 0) (x 5), HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Set.Icc (x 0) (x 5), HasDerivAt g (h t) t)
    (hh : ∀ t ∈ Set.Icc (x 0) (x 5), HasDerivAt h (k t) t)
    (hk : ∀ t ∈ Set.Icc (x 0) (x 5), HasDerivAt k (l t) t)
    (hl : ∀ t ∈ Set.Icc (x 0) (x 5), HasDerivAt l (m t) t) :
    ∃ t ∈ Set.Icc (x 0) (x 5), m t = 120 * dd x (fun i => f (x i)) := by
  let P := Lagrange.interpolate univ x (fun i => f (x i))
  have hi : Set.InjOn x (↑(univ : Finset (Fin 6))) := hs.injective.injOn
  have hr (i : Fin 6) : x i ∈ Set.Icc (x 0) (x 5) :=
    ⟨hs.monotone (by omega), hs.monotone (by omega)⟩
  have hz (i : Fin 6) : f (x i) - P.eval (x i) = 0 :=
    sub_eq_zero.mpr (Lagrange.eval_interpolate_at_node (fun i => f (x i)) hi (mem_univ i)).symm
  obtain ⟨u, hu, hru, hzu⟩ := advance (n := 5) x hs hr (fun t => f t - P.eval t)
    (fun t => g t - P.derivative.eval t) (fun t ht => (hf t ht).sub (P.hasDerivAt t)) hz
  obtain ⟨v, hv, hrv, hzv⟩ := advance (n := 4) u hu hru _
    (fun t => h t - P.derivative.derivative.eval t)
    (fun t ht => (hg t ht).sub (P.derivative.hasDerivAt t)) hzu
  obtain ⟨w, hw, hrw, hzw⟩ := advance (n := 3) v hv hrv _
    (fun t => k t - P.derivative.derivative.derivative.eval t)
    (fun t ht => (hh t ht).sub (P.derivative.derivative.hasDerivAt t)) hzv
  obtain ⟨y, hy, hry, hzy⟩ := advance (n := 2) w hw hrw _
    (fun t => l t - P.derivative.derivative.derivative.derivative.eval t)
    (fun t ht => (hk t ht).sub (P.derivative.derivative.derivative.hasDerivAt t)) hzw
  obtain ⟨z, -, hrz, hzz⟩ := advance (n := 1) y hy hry _
    (fun t => m t - P.derivative.derivative.derivative.derivative.derivative.eval t)
    (fun t ht => (hl t ht).sub (P.derivative.derivative.derivative.derivative.hasDerivAt t)) hzy
  refine ⟨z 0, hrz 0, (sub_eq_zero.mp (hzz 0)).trans ?_⟩
  change ((derivative^[5]) P).eval (z 0) = _
  unfold P
  rw [Lagrange.iterate_derivative_interpolate _ hi (by decide : 5 < #(univ : Finset (Fin 6)))]
  norm_num [dd, den, Finset.powersetCard_zero, Nat.factorial, Polynomial.eval_finsetSum]

def nodes (c : Fin 6 → ℕ) : Fin 6 → ℝ := fun i => c i

theorem mono_nodes {c : Fin 6 → ℕ} (hc : StrictMono c) : StrictMono (nodes c) := by
  intro i j hij
  unfold nodes
  exact_mod_cast (hc hij : c i < c j)

private def pairs := (univ : Finset (Fin 6 × Fin 6)).filter fun x => x.1 < x.2

private def vand (c : Fin 6 → ℕ) : ℤ := ∏ z ∈ pairs, ((c z.1 : ℤ) - c z.2)

private def iden (c : Fin 6 → ℕ) (i : Fin 6) : ℤ := ∏ j ∈ univ.erase i, ((c i : ℤ) - c j)

private theorem dv (c : Fin 6 → ℕ) (i : Fin 6) : iden c i ∣ vand c := by
  let f : Fin 6 → Fin 6 × Fin 6 := fun j => (min i j, max i j)
  have hsub : (univ.erase i).image f ⊆ pairs := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    have := (mem_erase.mp hj).1
    simp only [pairs, mem_filter, mem_univ, true_and, f]
    rcases lt_or_gt_of_ne this with h | h
    · rwa [min_eq_right h.le, max_eq_left h.le]
    · rwa [min_eq_left h.le, max_eq_right h.le]
  have hinj : Function.Injective f := by
    intro j k h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [f] at h1 h2
    rcases le_total i j with hij | hij <;> rcases le_total i k with hik | hik <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hij, hik] at h1 h2 <;> omega
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (fun z => ((c z.1 : ℤ) - c z.2)) hsub)
  rw [prod_image hinj.injOn]
  apply prod_dvd_prod_of_dvd
  intro j _
  change ((c i : ℤ) - c j) ∣ (c (min i j) : ℤ) - c (max i j)
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, ← neg_sub]
    exact neg_dvd.mpr (dvd_refl _)

private theorem iden_ne {c : Fin 6 → ℕ} (hc : StrictMono c) (i : Fin 6) : iden c i ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (by exact_mod_cast hc.injective.ne (mem_erase.mp hj).1.symm)

theorem den_bound {c : Fin 6 → ℕ} {S : ℕ}
    (hc : ∀ i j, i < j → S + c i ≤ c j) (i : Fin 6) :
    (S:ℝ)^5 ≤ |den (nodes c) i| := by
  unfold den
  rw [Finset.abs_prod]
  have hcnt : (univ.erase i).card = 5 := by simp
  calc
    _ = ∏ _j ∈ univ.erase i, (S:ℝ) := by rw [prod_const,hcnt]
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (by intros; positivity)
      intro j hj
      have h := (mem_erase.mp hj).1
      unfold nodes
      rcases lt_or_gt_of_ne h with h|h
      · have hs : (S:ℝ) + c j ≤ c i := by exact_mod_cast hc j i h
        exact le_trans (by linarith only [hs] : (S:ℝ) ≤ (c i:ℝ)-c j) (le_abs_self _)
      · have hs : (S:ℝ) + c i ≤ c j := by exact_mod_cast hc i j h
        exact le_trans (by linarith only [hs] : (S:ℝ) ≤ -((c i:ℝ)-c j)) (neg_le_abs _)

private theorem vand_bound {c : Fin 6 → ℕ} (hc : StrictMono c) :
    |(vand c : ℝ)| ≤ ((c 5 : ℝ) - c 0) ^ 15 := by
  have hcnt : pairs.card = 15 := by decide +kernel
  have h : StrictMono (nodes c) := mono_nodes hc
  have hl (i : Fin 6) : (c 0 : ℝ) ≤ c i := h.monotone (by omega : (0 : Fin 6) ≤ i)
  have hu (i : Fin 6) : (c i : ℝ) ≤ c 5 := h.monotone (by omega : i ≤ (5 : Fin 6))
  unfold vand
  rw [Int.cast_prod, Finset.abs_prod]
  calc
    _ ≤ ∏ _z ∈ pairs, ((c 5 : ℝ) - c 0) := by
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro z _
      push_cast
      exact abs_sub_le_iff.mpr ⟨sub_le_sub (hu _) (hl _), sub_le_sub (hu _) (hl _)⟩
    _ = _ := by rw [prod_const, hcnt]

/-- Five spacings per denominator, fifteen spacings for the common product. -/
theorem separation {c : Fin 6 → ℕ} (hc : StrictMono c) (X : Fin 6 → ℕ)
    (hne : dd (nodes c) (nodes X) ≠ 0) :
    1 ≤ ((c 5 : ℝ) - c 0) ^ 15 * |dd (nodes c) (nodes X)| := by
  have hv : vand c ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro z hz
    have h := hc (mem_filter.mp hz).2
    exact sub_ne_zero.mpr (by exact_mod_cast h.ne)
  choose a ha using (fun i => dv c i)
  have hvd : (vand c : ℝ) * dd (nodes c) (nodes X) =
      ((∑ i, (X i : ℤ) * a i : ℤ) : ℝ) := by
    rw [dd, mul_sum, Int.cast_sum]
    apply sum_congr rfl
    intro i _
    have hi : (iden c i : ℝ) ≠ 0 := by exact_mod_cast iden_ne hc i
    have hcast : (iden c i : ℝ) = den (nodes c) i := by simp [iden, den, nodes]
    rw [← hcast, ha i, Int.cast_mul, Int.cast_mul]
    unfold nodes
    push_cast
    field_simp
  have hne' : (∑ i, (X i : ℤ) * a i) ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hvd
    exact mul_ne_zero (by exact_mod_cast hv) hne hvd
  have h1 : (1 : ℝ) ≤ |(vand c : ℝ) * dd (nodes c) (nodes X)| := by
    rw [hvd]
    exact_mod_cast Int.one_le_abs hne'
  rw [abs_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (vand_bound hc) (abs_nonneg _))

end Erdos699I3.SixNodes
