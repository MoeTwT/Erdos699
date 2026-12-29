module

public import Erdos699.Eight025Pigeonhole
import all Erdos699.Eight025Pigeonhole
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Small integer relations for the contact construction

There are 14 coefficients for the auxiliary quartic and 78 for the
multiplier of degree at most eleven, against 91 truncated coefficients. For
a double point there are 14 + 15 variables against 28 coefficients.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm.SoloGrid.Contact
open Finset Quartic025

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000

abbrev Point := ℕ × ℕ

def tri (d : ℕ) : Finset Point :=
  ((range d) ×ˢ (range d)).filter (fun z => z.1+z.2 < d)

@[simp] theorem mem_tri {z : Point} {d : ℕ} : z ∈ tri d ↔ z.1+z.2 < d := by
  simp only [tri,mem_filter,mem_product,mem_range]
  omega

abbrev A := ↥((tri 5).erase (0,4))
abbrev B (l : ℕ) := ↥(tri l)
abbrev J (k : ℕ) := ↥(tri k)
abbrev I (l : ℕ) := A ⊕ B l

structure Room (l k : ℕ) : Prop where
  small : Fintype.card (I l) < 128
  slots : Fintype.card (J k) ≤ 91
  gap : Fintype.card (J k) < Fintype.card (I l)

theorem smooth_room : Room 12 13 := by
  constructor <;> simp only [I,A,B,J,Fintype.card_sum,Fintype.card_coe] <;> decide +kernel

theorem double_room : Room 5 7 := by
  constructor <;> simp only [I,A,B,J,Fintype.card_sum,Fintype.card_coe] <;> decide +kernel

variable {l k : ℕ}

private theorem packed {N C : ℕ} (hr : Room l k) (hn : 0 < N) (hc : 0 < C)
    (x : I l → Fin N) (w : I l → ℤ) (hw : ∀ i, (w i).natAbs ≤ C) :
    (∑ i, offsetTerm (x i) (w i)) < N*(C*128) := by
  have h (i : I l) : offsetTerm (x i) (w i) ≤ N*C := by
    unfold offsetTerm
    apply Nat.mul_le_mul _ (hw i)
    split
    · exact (x i).isLt.le
    omega
  refine lt_of_le_of_lt (sum_le_sum fun i _ => h i) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_comm (Fintype.card _),mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hr.small hc) hn

private theorem larger {D E : ℕ} (hr : Room l k) (hs : (E+7)*91 < D) :
    Fintype.card (J k → Fin (2^D*(2^E*128))) < Fintype.card (I l → Fin (2^D)) := by
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    show (128:ℕ) = 2^7 by decide,← pow_add,← pow_add,← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  have hi := Nat.mul_le_mul_left D hr.gap
  have hj := (Nat.mul_le_mul_left (E+7) hr.slots).trans_lt hs
  rw [Nat.mul_succ] at hi
  rw [Nat.add_mul]
  omega

theorem relation {D E : ℕ} (hr : Room l k) (hs : (E+7)*91 < D) (w : J k → I l → ℤ)
    (hw : ∀ p i, (w p i).natAbs ≤ 2^E) :
    ∃ c : I l → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, (c i).natAbs ≤ 2^D) ∧
      ∀ p, ∑ i, c i*w p i = 0 := by
  let f : (I l → Fin (2^D)) → J k → Fin (2^D*(2^E*128)) := fun x p =>
    ⟨∑ i, offsetTerm (x i) (w p i),
      packed hr (pow_pos (by decide) _) (pow_pos (by decide) _) x (w p) (hw p)⟩
  obtain ⟨x,y,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (larger hr hs)
  refine ⟨fun i => ((x i).val : ℤ)-(y i).val,?_,?_,?_⟩
  · by_contra! h
    apply hne
    funext i
    apply Fin.ext
    have := h i
    omega
  · intro i
    have := (x i).isLt
    have := (y i).isLt
    dsimp only
    omega
  intro p
  have he := congrArg Fin.val (congrFun heq p)
  change ∑ i, offsetTerm (x i) (w p i) = ∑ i, offsetTerm (y i) (w p i) at he
  simp_rw [← offset_diff]
  rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,he,sub_self]

end Erdos699.Peaks.Eight.JointForm.SoloGrid.Contact
