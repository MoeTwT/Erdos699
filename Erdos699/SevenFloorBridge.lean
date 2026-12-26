module

public import Erdos699.SevenFloorPrune
import all Erdos699.SevenFloorSweep

/-!
# From local jump comparisons and coarse intervals to all prime powers
-/

@[expose] public section
namespace Erdos699.Seven.Analytic.Bands
open Sweep

theorem full {P B : List Term} {E F : List Tail} {x y z d t b h r q : ℕ}
    (ht : test P B (⟨t,b⟩ :: E) x y z d = true)
    (hi : Band P B (E ++ F) 0 t h)
    (h₁ : last (E ++ F) ≤ h) (h₂ : (B.map Term.w).sum ≤ ((E ++ F).map Tail.w).sum)
    (hq : 1 < q) :
    floors P ((x+y+z)*r) q ≤ floors B ((x+y+z)*r) q + costs (E ++ F) ((x+y+z)*r) q +
      d * doubleCarry (x*r) (y*r) (z*r) q := by
  let N := (x+y+z)*r
  have hpos : 0 < q := Nat.zero_lt_of_lt hq
  rcases lt_or_ge N (t*q) with hs | hs
  · have hc : costs (⟨t,b⟩ :: E) N q ≤ costs (E ++ F) N q := by
      simp only [costs, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        ite_eq_right (not_le_of_gt hs), Nat.zero_add]
      exact Nat.le_add_right _ _
    exact (sweep (r:=r) ht hq).trans (Nat.add_le_add_right (Nat.add_le_add_left hc _) _)
  apply le_trans _ (Nat.le_add_right _ _)
  rcases lt_or_ge N (h*q) with he | he
  · exact (Nat.le_add_right _ 0).trans (hi hpos hs he)
  · rw [final_cost ((Nat.mul_le_mul_right _ h₁).trans he)]
    simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨⟨⟨⟨_, hd⟩, hp⟩, hb⟩, hsl⟩, _⟩, _⟩, _⟩ := ht
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hd hpos)
    exact (linear hpos hp).1.trans <| (Nat.mul_le_mul_right _ hsl).trans <|
      (linear hpos hb).2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left h₂ _))

end Erdos699.Seven.Analytic.Bands
