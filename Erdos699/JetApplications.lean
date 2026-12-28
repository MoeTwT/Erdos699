module

public import Erdos699.JetCases
public import Erdos699.JetSimple
public import Erdos699.JetDiagonal

/-!
# Fully verified bounds on the three row profiles

These bounds use only simple interpolation and thirteen lines. No high-order
rank hypothesis is used. The two right sides are respectively 1.01276 and
1.01124 times the threshold in the interpolation test.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {K : Type} [Field K] [CharZero K]

private def betaA : Fin 36 → ℕ :=
  ![58000, 29146, 26854, 19, 30505, 25476, 57429, 46775, 41103,
    54693, 38215, 34223, 56254, 33779, 37529, 0, 6317, 18762,
    23992, 6929, 0, 19741, 27723, 29262, 57405, 36540, 29329,
    0, 2, 30155, 31694, 32683, 34733, 38972, 31761, 0]

private def costA : Fin 13 → ℕ :=
  ![21216, 20530, 23831, 7929, 6323, 21399, 15140, 7862, 10901,
    8851, 16998, 25311, 16253]

private theorem certificateA :
    202552 = 8 + ∑ l, costA l ∧
    (∀ i, betaA i ≤ 1 + ∑ l, costA l * hit13 l i) ∧
    (∀ l, (∑ i, betaA i * hit13 l i) ≤ 202552) ∧
    (∀ t, 1000 * rowsA t ≤ ∑ i with row i = t, betaA i) := by
  decide +kernel

theorem all_degrees_2015_1025 (f : Plane K) (hf : f ≠ 0) (m : Fin 8 → ℕ)
    (hm : ∀ i, f ∈ pointIdeal (points K i) ^ m (row i)) :
    1000 * (∑ t, rowsA t * m t) ≤ 202552 * f.totalDegree := by
  obtain ⟨hD, hb, hL, hq⟩ := certificateA
  have h := peel_bound (points K) (points_injective K) 202552 8 betaA (fun _ => 1)
    costA hit13 hD hb hL (line13 K) (by decide) (simple_interpolation K)
    f hf (fun i => m (row i)) hm
  rw [Finset.mul_sum]
  simp_rw [← Nat.mul_assoc]
  exact row_bound row betaA (fun i => m (row i)) (fun t => 1000 * rowsA t) m hq
    (fun _ => le_rfl) h

private def betaB : Fin 36 → ℕ :=
  ![56000, 30850, 27150, 319, 27750, 27931, 58504, 47109, 40259,
    54128, 40286, 35041, 53279, 34364, 37030, 0, 4715, 18727,
    24900, 7658, 0, 16289, 29682, 30466, 55670, 37759, 30125,
    9, 0, 30801, 31586, 33186, 34306, 38879, 31242, 0]

private def costB : Fin 13 → ℕ :=
  ![23187, 19931, 23582, 7662, 7219, 22462, 15296, 8003, 10723,
    9603, 17098, 24593, 12881]

private theorem certificateB :
    202248 = 8 + ∑ l, costB l ∧
    (∀ i, betaB i ≤ 1 + ∑ l, costB l * hit13 l i) ∧
    (∀ l, (∑ i, betaB i * hit13 l i) ≤ 202248) ∧
    (∀ t, 1000 * rowsB t ≤ ∑ i with row i = t, betaB i) := by
  decide +kernel

theorem all_degrees_5102 (f : Plane K) (hf : f ≠ 0) (m : Fin 8 → ℕ)
    (hm : ∀ i, f ∈ pointIdeal (points K i) ^ m (row i)) :
    1000 * (∑ t, rowsB t * m t) ≤ 202248 * f.totalDegree := by
  obtain ⟨hD, hb, hL, hq⟩ := certificateB
  have h := peel_bound (points K) (points_injective K) 202248 8 betaB (fun _ => 1)
    costB hit13 hD hb hL (line13 K) (by decide) (simple_interpolation K)
    f hf (fun i => m (row i)) hm
  rw [Finset.mul_sum]
  simp_rw [← Nat.mul_assoc]
  exact row_bound row betaB (fun i => m (row i)) (fun t => 1000 * rowsB t) m hq
    (fun _ => le_rfl) h

end Erdos699.JetCover.Grid
