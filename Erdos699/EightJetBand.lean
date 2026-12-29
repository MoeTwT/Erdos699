module

public import Erdos699.EightJetCore177
public import Erdos699.EightJetRowMove

/-!
# A degree inequality with four unbounded row orders

For the occupied rows 0, 1, 2 and 5 assume the orders 65, 51, 41 and 22.
The other four orders are arbitrary natural numbers. Any violation of the
claimed degree bound can be moved to the single degree-177 test, by adding
an underfilled row or removing an overloaded row. Each move decreases the
distance to the target by one while preserving the degree defect.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid.Seven
open Finset RowMove

set_option Elab.async false
set_option maxHeartbeats 210000

def free : Finset (Fin 8) := {3,4,6,7}

def load (r : Fin 8 → ℕ) := ∑ t ∈ free, r t

def gap (t : Fin 8) (v : ℕ) := v - core t + (core t - v)

def distance (r : Fin 8 → ℕ) := ∑ t ∈ free, gap t (r t)

private theorem moved (r : Fin 8 → ℕ) (t : Fin 8) (ht : t ∈ free) (v : ℕ)
    (w : Fin 8 → ℕ → ℕ) :
    (∑ i ∈ free, w i (updateRow r t v i)) + w t (r t) =
      (∑ i ∈ free, w i (r i)) + w t v := by
  have he : (∑ i ∈ free.erase t, w i (updateRow r t v i)) =
      ∑ i ∈ free.erase t, w i (r i) := by
    apply sum_congr rfl
    intro i hi
    rw [updateRow,ite_eq_right (mem_erase.mp hi).1]
  rw [← add_sum_erase _ _ ht,← add_sum_erase _ (fun i => w i (r i)) ht,he,
    updateRow,ite_eq_left rfl]
  omega

theorem move (r : Fin 8 → ℕ) (t : Fin 8) (ht : t ∈ free) (v : ℕ)
    (h : ∀ i ∉ free, r i = core i) :
    load (updateRow r t v) + r t = load r + v ∧
    distance (updateRow r t v) + gap t (r t) = distance r + gap t v ∧
    ∀ i ∉ free, updateRow r t v i = core i := by
  refine ⟨moved r t ht v (fun _ z => z),moved r t ht v gap,?_⟩
  intro i hi
  have hn : i ≠ t := by rintro rfl; contradiction
  rw [updateRow,ite_eq_right hn,h i hi]

theorem load_eq (r : Fin 8 → ℕ) : load r = r 3 + r 4 + r 6 + r 7 := by
  simp [load,free,add_assoc]

private theorem cap180 (a b c e d : ℕ) (h3 : 4*a ≤ d) (h4 : 5*b ≤ d)
    (h6 : 7*c ≤ d) (h7 : 8*e ≤ d) (he : d = a+b+c+e+51) : d ≤ 180 := by
  have ht := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h3) (Nat.mul_le_mul_left 56 h4))
    (Nat.add_le_add (Nat.mul_le_mul_left 40 h6) (Nat.mul_le_mul_left 35 h7))
  clear h3 h4 h6 h7
  omega

private theorem cap179 (a b c e d : ℕ) (h3 : 4*a ≤ 180) (h4 : 5*b ≤ 180)
    (h6 : 7*c ≤ 180) (h7 : 8*e ≤ 180) (he : d = a+b+c+e+51) : d ≤ 179 := by omega

private theorem cap177 (a b c e d : ℕ) (h3 : 4*a ≤ 179) (h4 : 5*b ≤ 179)
    (h6 : 7*c ≤ 179) (h7 : 8*e ≤ 179) (he : d = a+b+c+e+51) : d ≤ 177 := by omega

/-- With no removable free row, the four orders cannot exceed the
corresponding entries of the maximal profile. -/
theorem upper (r : Fin 8 → ℕ)
    (h : ∀ t ∈ free, (t.val+1)*r t ≤ load r + 51) : ∀ t ∈ free, r t ≤ core t := by
  have h3 : 4*r 3 ≤ load r + 51 := h 3 (by decide)
  have h4 : 5*r 4 ≤ load r + 51 := h 4 (by decide)
  have h6 : 7*r 6 ≤ load r + 51 := h 6 (by decide)
  have h7 : 8*r 7 ≤ load r + 51 := h 7 (by decide)
  have hsum := load_eq r
  have h180 := cap180 _ _ _ _ (load r+51) h3 h4 h6 h7 (by rw [hsum])
  have h179 := cap179 _ _ _ _ (load r+51) (h3.trans h180) (h4.trans h180) (h6.trans h180) (h7.trans h180) (by rw [hsum])
  have h177 := cap177 _ _ _ _ (load r+51) (h3.trans h179) (h4.trans h179) (h6.trans h179) (h7.trans h179) (by rw [hsum])
  have e3 := h3.trans h177
  have e4 := h4.trans h177
  have e6 := h6.trans h177
  have e7 := h7.trans h177
  clear hsum h3 h4 h6 h7 h180 h179 h177
  intro t ht
  simp only [free,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · change r 3 ≤ 44; omega
  · change r 4 ≤ 35; omega
  · change r 6 ≤ 25; omega
  · change r 7 ≤ 22; omega

variable {K : Type} [Field K] [CharZero K]
end Erdos699.JetCover.Grid.Seven
