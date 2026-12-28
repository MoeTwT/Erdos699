module

public import Erdos699.JetDual
public import Erdos699.JetDualLines
public import Erdos699.JetPure
public import Erdos699.JetWeights

/-!
# Exact limits of the line argument on the two profiles

The lower bound allows an arbitrary finite family of lines and an optional
uniform simple interpolation term. Only twelve line constraints are imposed
on the point weights. The two certificates attaining the bounds use thirteen
lines and satisfy all the restrictions required for factor removal.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid

set_option maxRecDepth 9000
set_option maxHeartbeats 2000000

/-- A rational line budget after clearing denominators. The normalization
is D / (200 k) when k is positive. The test lines may be chosen freely. -/
def LineBudget (K : Type) [Field K] [DecidableEq K] (q : Fin 8 → ℕ) (k D : ℕ) : Prop :=
  ∃ (n r : ℕ) (β : Fin 36 → ℕ) (a : Fin n → ℕ) (M : Fin n → Fin 36 → ℕ),
    (∀ l, ∃ A B C : K, (A ≠ 0 ∨ B ≠ 0) ∧
      ∀ i, M l i = if A * (x i : K) + B * (y i : K) = C then 1 else 0) ∧
    (∀ t, q t * k ≤ ∑ i with row i = t, β i) ∧
    (∀ i, β i ≤ r + ∑ l, a l * M l i) ∧
    8 * r + (∑ l, a l) ≤ D ∧
    (∀ j, (∑ i, β i * hit j i) ≤ D)

private def prices : Fin 8 → ℕ := ![3146,2123,1270,1680,1344,569,960,800]
private def deductions : Fin 12 → ℕ := ![960,960,0,569,569,0,310,310,118,118,0,0]

private theorem lower {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {q : Fin 8 → ℕ} {k D : ℕ} (h : LineBudget K q k D) :
    (∑ t, q t * prices t) * k ≤ 6720 * D := by
  obtain ⟨n,r,β,a,M,hM,hq,hβ,hd,hL⟩ := h
  apply dual_6720 row q prices β witness M hit a deductions k r D hq hβ hd hL
  · decide +kernel
  · intro l
    obtain ⟨A,B,C,hab,he⟩ := hM l
    simpa only [he, mul_ite, mul_one, mul_zero] using witness_line A B C hab
  · decide +kernel
  · decide +kernel

private theorem feasible (K : Type) [Field K] [CharZero K] [DecidableEq K]
    (q : Fin 8 → ℕ) (k D : ℕ) (β : Fin 36 → ℕ) (a : Fin 13 → ℕ)
    (hD : D = ∑ l, a l) (hb : ∀ i, β i ≤ ∑ l, a l * hit13 l i)
    (hl : ∀ l, (∑ i, β i * hit13 l i) ≤ D)
    (hq : ∀ t, q t * k ≤ ∑ i with row i = t, β i) :
    LineBudget K q k D := by
  refine ⟨13,0,β,a,hit13,?_,hq,by simpa using hb,by simp [hD],?_⟩
  · intro l
    obtain ⟨j,t,A,B,S,hjt,hS,hM⟩ := line13 K l
    fin_cases j <;> fin_cases t <;> try exact (hjt rfl).elim
    · refine ⟨1,-A,B,Or.inl one_ne_zero,fun i => ?_⟩
      simp [hM, hS, points, ← sub_eq_add_neg, sub_eq_iff_eq_add, add_comm]
    · refine ⟨-A,1,B,Or.inr one_ne_zero,fun i => ?_⟩
      rw [add_comm (-A * _) _, one_mul, neg_mul, ← sub_eq_add_neg]
      simp [hM, hS, points, sub_eq_iff_eq_add, add_comm]
  · intro j
    simpa only [hit13_castSucc] using hl j.castSucc

private def gridA : Fin 36 → ℕ :=
  ![935424, 432939, 470229, 411264, 491904, 0, 881969,
    662794, 754454, 926383, 605140, 544790, 907200, 551914,
    616556, 0, 111721, 387004, 302468, 101975, 0,
    0, 473065, 589455, 925824, 471921, 447191, 318144,
    0, 512233, 628623, 560147, 527149, 511089, 486359,
    0]

private def scaleA : Fin 13 → ℕ :=
  ![330964, 342380, 384384, 101975, 127849, 345216, 126705,
    244239, 142765, 175763, 274176, 408240, 262080]

private theorem dataA :
    3266736 = ∑ l, scaleA l ∧
    (∀ i, gridA i ≤ ∑ l, scaleA l * hit13 l i) ∧
    (∀ l, (∑ i, gridA i * hit13 l i) ≤ 3266736) ∧
    (∀ t, rowsA t * 16128 ≤ ∑ i with row i = t, gridA i) := by
  decide +kernel

/-- Exact optimum among these line budgets, with arbitrary rational weights. -/
theorem optimum_2015_1025 (K : Type) [Field K] [CharZero K] [DecidableEq K] :
    (∀ k D, LineBudget K rowsA k D → 68057 * (200 * k) ≤ 67200 * D) ∧
    ∃ k D, 0 < k ∧ LineBudget K rowsA k D ∧ 68057 * (200 * k) = 67200 * D := by
  constructor
  · intro k D h
    have hs := lower h
    rw [show (∑ t, rowsA t * prices t) = 1361140 by decide +kernel] at hs
    omega
  · obtain ⟨hd,hb,hl,hq⟩ := dataA
    exact ⟨16128,3266736,by decide,feasible K rowsA 16128 3266736 gridA scaleA
      hd hb hl hq,by decide⟩

/-- The attaining certificate applies to every nonzero polynomial. -/
theorem line_bound_2015_1025 {K : Type} [Field K] [CharZero K]
    (f : Plane K) (hf : f ≠ 0) (m : Fin 8 → ℕ)
    (hm : ∀ i, f ∈ pointIdeal (points K i) ^ m (row i)) :
    67200 * (∑ t, rowsA t * m t) ≤ 68057 * 200 * f.totalDegree := by
  obtain ⟨hd,hb,hl,hq⟩ := dataA
  have h := pure_rows 3266736 16128 gridA scaleA rowsA hd hb hl hq f hf m hm
  omega

private def gridB : Fin 36 → ℕ :=
  ![57388800, 27528308, 31910092, 28669828, 28438200, 280772, 55471631,
    41589095, 47939995, 59959279, 38203268, 35507628, 54596220, 35613492,
    41039392, 0, 5832780, 25475968, 19230932, 6849120, 0,
    0, 31421060, 38913480, 57049640, 31016920, 29875400, 16683500,
    0, 32562980, 40055400, 35408492, 33756968, 32158840, 31017320,
    0]

private def scaleB : Fin 13 → ℕ :=
  ![20679188, 23515312, 24168200, 6849120, 8394780, 23026280, 7990640,
    15887200, 9588768, 11240292, 17524080, 25203675, 13194300]

private theorem dataB :
    207261835 = ∑ l, scaleB l ∧
    (∀ i, gridB i ≤ ∑ l, scaleB l * hit13 l i) ∧
    (∀ l, (∑ i, gridB i * hit13 l i) ≤ 207261835) ∧
    (∀ t, rowsB t * 1024800 ≤ ∑ i with row i = t, gridB i) := by
  decide +kernel

/-- Exact optimum among these line budgets, with arbitrary rational weights. -/
theorem optimum_5102 (K : Type) [Field K] [CharZero K] [DecidableEq K] :
    (∀ k D, LineBudget K rowsB k D → 679547 * (200 * k) ≤ 672000 * D) ∧
    ∃ k D, 0 < k ∧ LineBudget K rowsB k D ∧ 679547 * (200 * k) = 672000 * D := by
  constructor
  · intro k D h
    have hs := lower h
    rw [show (∑ t, rowsB t * prices t) = 1359094 by decide +kernel] at hs
    omega
  · obtain ⟨hd,hb,hl,hq⟩ := dataB
    exact ⟨1024800,207261835,by decide,feasible K rowsB 1024800 207261835 gridB scaleB
      hd hb hl hq,by decide⟩

/-- The attaining certificate applies to every nonzero polynomial. -/
theorem line_bound_5102 {K : Type} [Field K] [CharZero K]
    (f : Plane K) (hf : f ≠ 0) (m : Fin 8 → ℕ)
    (hm : ∀ i, f ∈ pointIdeal (points K i) ^ m (row i)) :
    672000 * (∑ t, rowsB t * m t) ≤ 679547 * 200 * f.totalDegree := by
  obtain ⟨hd,hb,hl,hq⟩ := dataB
  have h := pure_rows 207261835 1024800 gridB scaleB rowsB hd hb hl hq f hf m hm
  omega

/-- Even allowing arbitrarily many lines and a simple interpolation term
cannot reach coefficient one at these profiles. -/
theorem no_exact_line_budget (K : Type) [Field K] [CharZero K] [DecidableEq K]
    (k : ℕ) (hk : 0 < k) :
    ¬LineBudget K rowsA k (200 * k) ∧ ¬LineBudget K rowsB k (200 * k) := by
  constructor
  · intro h
    have := (optimum_2015_1025 K).1 k _ h
    omega
  · intro h
    have := (optimum_5102 K).1 k _ h
    omega

end Erdos699.JetCover.Grid
