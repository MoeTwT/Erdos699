module

public import Erdos699.EightWideLineGrid
public import Erdos699.EightWideLineMoments
import Mathlib.Tactic.Ring

/-! # The eight stored weights and their polynomial meaning -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide
open Finset MvPolynomial

set_option Elab.async false
set_option maxHeartbeats 1200000

theorem Row.total_eq (r : Row) : r.total = ∑ i ∈ range 8, r.get i := by
  simp [sum_range_succ,Row.total,Row.get]

theorem Row.first_eq (r : Row) : r.first = Wide.first (range 8) r.get := by
  simp [sum_range_succ,Wide.first,Row.first,Row.get]
  ring

theorem Row.second_eq (r : Row) : r.second = Wide.second (range 8) r.get := by
  simp [sum_range_succ,Wide.second,Row.second,Row.get]
  ring

theorem Row.count_eq (r : Row) : r.count = ((range 8).filter fun i => r.get i ≠ 0).card := by
  rw [Finset.card_filter]
  simp [sum_range_succ,Row.count,Row.get]

theorem Row.value_eq (r : Row) (z : ℤ) :
    r.value z = splitValue (range 8) r.get z := by
  simp [prod_range_succ,splitValue,Row.value,Row.get]

def Grid.Jets (w : Grid) (F : Biv) : Prop :=
  ∀ t < 8, ∀ s < 8, ∀ e : Exp2, e 0 + e 1 < (w.get t).get s →
    (shiftAt ![(t:ℤ),(s:ℤ)] F).coeff e = 0

def Grid.Full (w : Grid) (d : ℕ) : Prop :=
  ∀ t ∈ ([3,4,6,7] : List ℕ), (w.get t).total = d

theorem Grid.free_sections {w : Grid} {F : Biv} {d : ℕ}
    (ha : Prime F) (he : F.totalDegree = d) (hd : 2 ≤ d) (hw : w.Jets F) (hs : w.Full d) :
    ∃ A B C D E G : ℤ, A ≠ 0 ∧ ∀ t ∈ ([3,4,6,7] : List ℕ),
      ((w.get t).first:ℤ)*A = B + t*C ∧
      ((w.get t).second:ℤ)*A^2 = D + t*E + (t:ℤ)^2*G ∧
      ∀ y : ℤ, eval ![(t:ℤ),y] F = A*(w.get t).value y := by
  obtain ⟨A,B,C,D,E,G,h⟩ := vertical_moments ha he hd
  have each (t : ℕ) (ht : t ∈ ([3,4,6,7] : List ℕ)) :=
    h t (range 8) (w.get t).get (fun s hmem => hw t (by simp at ht; omega) s
      (mem_range.mp hmem)) ((w.get t).total_eq.symm.trans (hs t ht))
  refine ⟨A,B,C,D,E,G,(each 3 (by decide)).1.1,?_⟩
  intro t ht
  obtain ⟨⟨_,h1,h2⟩,h3⟩ := each t ht
  rw [Row.first_eq,Row.second_eq]
  exact ⟨h1,h2,fun y => by rw [Row.value_eq]; exact h3 y⟩

theorem Grid.free_moments {w : Grid} {F : Biv} {d : ℕ}
    (ha : Prime F) (he : F.totalDegree = d) (hd : 2 ≤ d) (hw : w.Jets F) (hs : w.Full d) :
    w.r6.first + 2*w.r3.first = 3*w.r4.first ∧
    w.r7.first + 3*w.r3.first = 4*w.r4.first ∧
    w.r7.second + 2*w.r4.second = w.r3.second + 2*w.r6.second := by
  obtain ⟨A,B,C,D,E,G,hn,h⟩ := Grid.free_sections ha he hd hw hs
  obtain ⟨a1,a2,_⟩ := h 3 (by decide)
  obtain ⟨b1,b2,_⟩ := h 4 (by decide)
  obtain ⟨c1,c2,_⟩ := h 6 (by decide)
  obtain ⟨d1,d2,_⟩ := h 7 (by decide)
  simp only [Grid.get,Nat.cast_ofNat] at a1 a2 b1 b2 c1 c2 d1 d2
  refine ⟨Int.ofNat_inj.mp (mul_right_cancel₀ hn ?_),
    Int.ofNat_inj.mp (mul_right_cancel₀ hn ?_),Int.ofNat_inj.mp (mul_right_cancel₀
      (pow_ne_zero 2 hn) ?_)⟩
  · rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,add_mul,mul_assoc,mul_assoc _ _ A,c1,a1,b1]
    simp only [Nat.cast_ofNat]
    ring
  · rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,add_mul,mul_assoc,mul_assoc _ _ A,d1,a1,b1]
    simp only [Nat.cast_ofNat]
    ring
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,add_mul,add_mul,
    mul_assoc,mul_assoc _ _ (A^2),d2,b2,a2,c2]
  simp only [Nat.cast_ofNat]
  ring

end Erdos699.Peaks.Eight.Quint.Wide
