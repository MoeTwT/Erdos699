module

public import Erdos699.JetPlane

/-!
# The triangular grid and twelve lines

The rows have lengths one through eight. Each row lists the points in order
of increasing first coordinate. All incidence tests use natural numbers.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid

/-- Row number, starting at zero. The cutoffs are the triangular numbers. -/
def row (i : Fin 36) : Fin 8 :=
  if i.val < 1 then 0 else if i.val < 3 then 1 else if i.val < 6 then 2 else
  if i.val < 10 then 3 else if i.val < 15 then 4 else if i.val < 21 then 5 else
  if i.val < 28 then 6 else 7

def x (i : Fin 36) : ℕ := i.val - (row i).val * ((row i).val + 1) / 2

def y (i : Fin 36) : ℕ := (row i).val - x i

theorem row_eq (i : Fin 36) : (row i).val = x i + y i := by
  revert i
  decide

private theorem index_eq (i : Fin 36) :
    i.val = (x i + y i) * (x i + y i + 1) / 2 + x i := by
  revert i
  decide

def points (K : Type) [Field K] (i : Fin 36) : Fin 2 → K := ![(x i : K), (y i : K)]

theorem points_injective (K : Type) [Field K] [CharZero K] : Function.Injective (points K) := by
  intro i j h
  have hx : x i = x j := Nat.cast_injective (R := K) (congrFun h 0)
  have hy : y i = y j := Nat.cast_injective (R := K) (congrFun h 1)
  apply Fin.ext
  rw [index_eq i, index_eq j, hx, hy]

/-- The coordinate held constant on a line. -/
inductive Axis where
  | vertical
  | horizontal
  | diagonal

def coordinate : Axis → Fin 36 → ℕ
  | .vertical => x
  | .horizontal => y
  | .diagonal => fun i => x i + y i

/-- The chosen lines, ordered by decreasing size and then lexicographically
by their lists of point indices. -/
def lines : Fin 12 → Axis × ℕ :=
  ![(.vertical, 0), (.horizontal, 0), (.diagonal, 7),
    (.horizontal, 1), (.vertical, 1), (.diagonal, 6),
    (.horizontal, 2), (.vertical, 2), (.horizontal, 3), (.vertical, 3),
    (.diagonal, 4), (.diagonal, 3)]

def hit (l : Fin 12) (i : Fin 36) : ℕ :=
  if coordinate (lines l).1 i = (lines l).2 then 1 else 0

private theorem equation (K : Type) [Field K] [CharZero K] (d : Axis) (c : ℕ) :
    ∃ (j k : Fin 2) (a b : K), j ≠ k ∧
      ∀ i, coordinate d i = c ↔ points K i j = a * points K i k + b := by
  cases d with
  | vertical =>
    refine ⟨0, 1, 0, c, by decide, ?_⟩
    intro i
    simp [coordinate, points]
  | horizontal =>
    refine ⟨1, 0, 0, c, by decide, ?_⟩
    intro i
    simp [coordinate, points]
  | diagonal =>
    refine ⟨0, 1, -1, c, by decide, ?_⟩
    intro i
    rw [neg_one_mul, neg_add_eq_sub, eq_sub_iff_add_eq]
    change x i + y i = c ↔ (x i : K) + (y i : K) = c
    rw [← Nat.cast_add, Nat.cast_inj]

theorem line (K : Type) [Field K] [CharZero K] (l : Fin 12) :
    ∃ (j k : Fin 2) (a b : K) (s : Finset (Fin 36)), j ≠ k ∧
      (∀ i, i ∈ s ↔ points K i j = a * points K i k + b) ∧
      (∀ i, hit l i = if i ∈ s then 1 else 0) := by
  obtain ⟨j, k, a, b, hjk, h⟩ := equation K (lines l).1 (lines l).2
  refine ⟨j, k, a, b, Finset.univ.filter (fun i => coordinate (lines l).1 i = (lines l).2),
    hjk, ?_, ?_⟩
  · intro i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h i
  · intro i
    simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and]

end Erdos699.JetCover.Grid
