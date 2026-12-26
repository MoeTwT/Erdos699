module

public import Erdos699.SevenSharpHead

/-!
# Bounded checks of the individual factorial estimates

Partitioning the list keeps each comparison of large powers local to
one certificate block. The floor estimates use the original lists.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic.Sharp

def ratedOK (S t : ℕ) (P : List Rated) : Prop :=
  (P.all fun e => decide (ready e S t)) = true

instance (S t : ℕ) (P : List Rated) : Decidable (ratedOK S t P) := by
  unfold ratedOK
  infer_instance

theorem ratedOK_split {S t : ℕ} (n : ℕ) (P : List Rated)
    (a : ratedOK S t (P.take n)) (b : ratedOK S t (P.drop n)) :
    ratedOK S t P := by
  unfold ratedOK at *
  rw [← List.take_append_drop n P, List.all_append, a, b]
  rfl

end Erdos699.Seven.Analytic.Sharp
