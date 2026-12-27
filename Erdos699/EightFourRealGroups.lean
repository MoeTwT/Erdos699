module

public import Erdos699.EightFourRealBound
public import Mathlib.Data.Finset.Sort

/-!
# Splitting the alternant weight into the three line integrals

Group the coordinates by line. Each group contributes an ordinary squared
Vandermonde and a horizontal factor with exponent l(k−l), where l is
the number of coordinates in this group.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Finset Matrix
variable {k : ℕ}

set_option maxHeartbeats 400000

def lineGroup (a : Fin k → Fin 3) (c : Fin 3) : Finset (Fin k) :=
  univ.filter (fun i => a i = c)

def groupHeights (a : Fin k → Fin 3) (y : Fin k → ℝ) (c : Fin 3) :
    Fin (lineGroup a c).card → ℝ := fun i => y ((lineGroup a c).orderEmbOfFin rfl i)

theorem group_prod (s : Finset (Fin k)) (f : Fin k → ℝ) :
    (∏ i ∈ s, f i) = ∏ i, f (s.orderEmbOfFin rfl i) := by
  exact (congrArg (fun u : Finset (Fin k) => ∏ i ∈ u, f i)
    (map_orderEmbOfFin_univ s rfl)).symm.trans (prod_map _ _ f)

private theorem group_square (s : Finset (Fin k)) (y : Fin k → ℝ) :
    (∏ i ∈ s, ∏ j ∈ s with i < j, (y j - y i)^2) =
      (vandermonde (fun i => y (s.orderEmbOfFin rfl i))).det ^ 2 := by
  rw [group_prod, det_vandermonde]
  simp only [← prod_pow]
  refine prod_congr rfl (fun i _ => ?_)
  rw [prod_filter, group_prod]
  simp only [OrderEmbedding.lt_iff_lt]
  rw [← prod_filter, show (univ.filter fun j => i < j) = Ioi i by ext; simp]

private theorem intra_line (a : Fin k → Fin 3) (y : Fin k → ℝ) :
    (∏ i, ∏ j ∈ Ioi i, if a j = a i then (y j - y i)^2 else 1) =
      ∏ c, (vandermonde (groupHeights a y c)).det ^ 2 := by
  rw [← prod_fiberwise univ a]
  apply prod_congr rfl
  intro c _
  change (∏ i ∈ lineGroup a c, ∏ j ∈ Ioi i, if a j = a i then (y j - y i)^2 else 1) =
    (vandermonde (fun i => y ((lineGroup a c).orderEmbOfFin rfl i))).det ^ 2
  rw [← group_square]
  refine prod_congr rfl (fun i hi => ?_)
  have h : a i = c := (mem_filter.mp hi).2
  rw [← prod_filter]
  refine prod_congr ?_ (fun _ _ => rfl)
  ext j
  simp [lineGroup, h, and_comm]

private theorem triangle_split (f : Fin k → Fin k → ℝ) (hf : ∀ i, f i i = 1) :
    (∏ i, ∏ j ∈ Ioi i, f i j * f j i) = ∏ i, ∏ j, f i j := by
  have hswap : (∏ i, ∏ j ∈ Ioi i, f j i) =
      ∏ j, ∏ i ∈ Iio j, f j i := prod_comm' (fun _ _ => by simp)
  simp only [prod_mul_distrib]
  rw [hswap, ← prod_mul_distrib]
  refine prod_congr rfl (fun i _ => ?_)
  have hu : Ioi i ∪ Iio i = univ.erase i := by
    ext j
    simp only [mem_union, mem_Ioi, mem_Iio, mem_erase, mem_univ, and_true, ne_iff_lt_or_gt]
    exact or_comm
  have hd : Disjoint (Ioi i) (Iio i) :=
    disjoint_left.mpr (fun _ h₁ h₂ => (mem_Ioi.mp h₁).asymm (mem_Iio.mp h₂))
  rw [← prod_union hd, hu]
  simpa only [hf, mul_one] using prod_erase_mul univ (f i) (mem_univ i)

private theorem cross_line (a : Fin k → Fin 3) (ρ : Fin 3 → ℝ) :
    let f := fun i j => if a j ≠ a i then ρ (a i) else 1
    (∏ i, ∏ j ∈ Ioi i, f i j * f j i) =
      ∏ c, ρ c ^ ((lineGroup a c).card * (k - (lineGroup a c).card)) := by
  intro f
  rw [triangle_split f (fun i => by simp [f])]
  have he (i : Fin k) : (∏ j, f i j) = ρ (a i) ^ (k - (lineGroup a (a i)).card) := by
    unfold f
    rw [← prod_filter, prod_const]
    have h := card_filter_add_card_filter_not (s := univ) (fun j => a j = a i)
    rw [card_univ, Fintype.card_fin] at h
    unfold lineGroup
    congr 1
    have hh := congrArg (fun n => n - (univ.filter (fun j => a j = a i)).card) h
    simpa only [Nat.add_sub_cancel_left] using hh
  simp only [he]
  rw [← prod_fiberwise' univ a (fun c => ρ c ^ (k - (lineGroup a c).card))]
  refine prod_congr rfl (fun c _ => ?_)
  rw [prod_const, ← pow_mul, Nat.mul_comm]
  rfl

/-- Separation of the horizontal constants from the three ordinary
Vandermonde squares, with exact exponents for every line size. -/
theorem line_pair_grouping (a : Fin k → Fin 3) (q ρ : Fin 3 → ℝ) (y : Fin k → ℝ)
    (hq : Function.Injective q) (hρ : ∀ c d, c ≠ d → (q d - q c)^2 = ρ c * ρ d) :
    (∏ i, ∏ j ∈ Ioi i,
      if q (a j) = q (a i) then (y j - y i)^2 else (q (a j) - q (a i))^2) =
    ∏ c, (vandermonde (groupHeights a y c)).det ^ 2 *
      ρ c ^ ((lineGroup a c).card * (k - (lineGroup a c).card)) := by
  let f := fun i j => if a j ≠ a i then ρ (a i) else 1
  have h := cross_line a ρ
  change (∏ i, ∏ j ∈ Ioi i, f i j * f j i) = _ at h
  rw [prod_mul_distrib, ← intra_line, ← h, ← prod_mul_distrib]
  refine prod_congr rfl (fun i _ => ?_)
  rw [← prod_mul_distrib]
  refine prod_congr rfl (fun j _ => ?_)
  by_cases h : a j = a i
  · simp [f, h]
  simp [f, hq.eq_iff, h, Ne.symm h, hρ _ _ (Ne.symm h)]

end Erdos699.Peaks.Eight.FourPoint
