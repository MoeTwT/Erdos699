module
public import Erdos699.CubicSixNodes

/-!
# An integer minor of the six-node interpolation matrix

For two different nodes the incident edge products meet in just
one factor. In the minor the numerator supplies precisely that factor.
-/

@[expose] public section
namespace Erdos699I3.SixNodes.Minor
open Finset

private def pairs := (univ : Finset (Fin 6 × Fin 6)).filter fun x => x.1 < x.2

private def vand (c : Fin 6 → ℕ) : ℤ := ∏ z ∈ pairs, ((c z.1 : ℤ) - c z.2)

private def iden (c : Fin 6 → ℕ) (i : Fin 6) : ℤ := ∏ j ∈ univ.erase i, ((c i : ℤ) - c j)

private def star (i : Fin 6) : Finset (Fin 6 × Fin 6) :=
  (univ.erase i).image (fun j => (min i j,max i j))

private def edge (c : Fin 6 → ℕ) (z : Fin 6 × Fin 6) : ℤ := (c z.1:ℤ)-c z.2

private theorem sub : ∀ i, star i ⊆ pairs := by decide +kernel

private theorem meet : ∀ i j, i ≠ j → star i ∩ star j = {(min i j,max i j)} := by
  decide +kernel

private theorem onStar (c : Fin 6 → ℕ) (i : Fin 6) :
    iden c i ∣ ∏ z ∈ star i, edge c z := by
  let f : Fin 6 → Fin 6 × Fin 6 := fun j => (min i j, max i j)
  have hinj : Function.Injective f := by
    intro j k h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [f] at h1 h2
    rcases le_total i j with hij | hij <;> rcases le_total i k with hik | hik <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hij, hik] at h1 h2 <;> omega
  change iden c i ∣ ∏ z ∈ (univ.erase i).image f, edge c z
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

private theorem div_pair (c : Fin 6 → ℕ) (i j : Fin 6) :
    iden c i * iden c j ∣ vand c * ((c j:ℤ)-c i) := by
  by_cases h : i=j
  · simp [h]
  have hu : ∏ z ∈ star i ∪ star j, edge c z ∣ vand c :=
    prod_dvd_prod_of_subset _ _ (edge c) (union_subset (sub i) (sub j))
  have hi : ∏ z ∈ star i ∩ star j, edge c z ∣ (c j:ℤ)-c i := by
    rw [meet i j h,prod_singleton]
    change (c (min i j):ℤ)-c (max i j) ∣ (c j:ℤ)-c i
    rcases le_total i j with he|he
    · rw [min_eq_left he,max_eq_right he,← neg_sub (c i:ℤ) (c j:ℤ)]
      exact dvd_neg.mpr dvd_rfl
    · rw [min_eq_right he,max_eq_left he]
  have hd := mul_dvd_mul hu hi
  rw [prod_union_inter] at hd
  exact (mul_dvd_mul (onStar c i) (onStar c j)).trans hd

noncomputable def moment (c X : Fin 6 → ℕ) (k : ℕ) :=
  dd (nodes c) (fun i => nodes X i * nodes c i ^ k)

noncomputable def det (c X : Fin 6 → ℕ) :=
  moment c X 0 * moment c X 2 - (moment c X 1)^2

private theorem clears {c X : Fin 6 → ℕ} (hc : StrictMono c) :
    ∃ z : ℤ, (vand c:ℝ)*det c X = z := by
  choose a ha using div_pair c
  refine ⟨∑ i, ∑ j, (X i:ℤ)*X j*c j*a i j,?_⟩
  unfold det moment dd
  rw [sq,sum_mul_sum,sum_mul_sum,← sum_sub_distrib,mul_sum,Int.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib,mul_sum,Int.cast_sum]
  apply sum_congr rfl
  intro j _
  have hi : (iden c i:ℝ) ≠ 0 := by exact_mod_cast iden_ne hc i
  have hj : (iden c j:ℝ) ≠ 0 := by exact_mod_cast iden_ne hc j
  have hcast (l : Fin 6) : den (nodes c) l = (iden c l:ℝ) := by simp [iden,den,nodes]
  have he := congrArg (Int.cast (R := ℝ)) (ha i j)
  rw [hcast,hcast]
  unfold nodes
  push_cast at he ⊢
  field_simp
  linear_combination (X i:ℝ)*X j*c j*he

theorem separation {c X : Fin 6 → ℕ} (hc : StrictMono c) (hpos : 0 < det c X) :
    1 ≤ (nodes c 5 - nodes c 0)^15 * det c X := by
  obtain ⟨z,hz⟩ := clears (X := X) hc
  have hv : vand c ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro z hz
    have h := hc (mem_filter.mp hz).2
    exact sub_ne_zero.mpr (by exact_mod_cast h.ne)
  have hz0 : z ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at hz
    exact mul_ne_zero (by exact_mod_cast hv) hpos.ne' hz
  have h1 : (1:ℝ) ≤ |(vand c:ℝ)*det c X| := by
    rw [hz]
    exact_mod_cast Int.one_le_abs hz0
  rw [abs_mul,abs_of_pos hpos] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (vand_bound hc) hpos.le)

end Erdos699I3.SixNodes.Minor
