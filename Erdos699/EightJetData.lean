module

public import Erdos699.EightJetDigits
public import Erdos699.EightJetLineCover
public import Erdos699.EightTopTable
import Mathlib.Data.List.GetD

/-! # Checking jets of coefficient tables by binary Horner evaluation -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction
open Finset MvPolynomial Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 1600000

noncomputable def tableNat (m : Table) : NatPlane :=
  ∑ i ∈ range m.length, ∑ j ∈ range (m.getD i []).length,
    C ((m.getD i []).getD j 0) * X 0 ^ i * X 1 ^ j

theorem modulo_table (p : ℕ) (m : Table) :
    modulo p (tableNat m) = polyTable p m := by
  simp [modulo, tableNat, polyTable]

def fits (d : ℕ) (m : Table) : Bool :=
  (List.range m.length).all fun i => decide (i + (m.getD i []).length ≤ d+1)

theorem fits_sound {p d : ℕ} [Fact p.Prime] {m : Table} (h : fits d m = true) :
    polyTable p m ∈ space (ZMod p) (d+1) := by
  refine mem_space.mpr (Or.inr (Nat.lt_succ_of_le ?_))
  unfold polyTable
  refine totalDegree_finsetSum_le fun i hi => totalDegree_finsetSum_le fun j hj => ?_
  apply (totalDegree_mul _ _).trans
  apply (add_le_add ((totalDegree_mul _ _).trans (add_le_add le_rfl
    (totalDegree_pow _ _))) (totalDegree_pow _ _)).trans
  simp only [totalDegree_C, totalDegree_X, zero_add, mul_one]
  have he := of_decide_eq_true (List.all_eq_true.mp h i
    (List.mem_range.mpr (mem_range.mp hi)))
  have := mem_range.mp hj
  omega

def step (u a c z : ℕ) := (z <<< u) + z*a + c

private theorem horner_list {α : Type} (l : List α) (e : α) (f : α → ℕ) (u a : ℕ) :
    l.foldr (fun c z => step u a (f c) z) 0 =
      ∑ i ∈ range l.length, f (l.getD i e) * (2^u+a)^i := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.foldr_cons, ih, List.length_cons, sum_range_succ']
    simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, pow_zero, mul_one, pow_succ, ← mul_assoc, ← sum_mul]
    unfold step
    rw [Nat.shiftLeft_eq]
    ring

abbrev Evaluation := ℕ → ℕ → ℕ → ℕ → ℕ

def horner (m : Table) (u v a b : ℕ) : ℕ :=
  m.foldr (fun row z => step u a (row.foldr (step v b) 0) z) 0

theorem horner_eq (m : Table) (u v a b : ℕ) :
    horner m u v a b = eval ![2^u+a,2^v+b] (tableNat m) := by
  unfold horner
  rw [horner_list m [] (fun row => row.foldr (step v b) 0) u a]
  simp only [tableNat, map_sum, map_mul, map_pow, eval_C, eval_X]
  refine sum_congr rfl fun i _ => ?_
  have hf := horner_list (m.getD i []) 0 id v b
  simp only [id_eq] at hf
  rw [hf, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  change _ * (2^v+b)^j * (2^u+a)^i = _ * (2^u+a)^i * (2^v+b)^j
  exact mul_right_comm _ _ _

def passes (p : ℕ) (E : Evaluation) (x y r : ℕ) : Bool :=
  let h := (E 0 0 x y).log2 + 1
  testDigits p h r (E (h*r) (h*(r+1)) x y)

theorem passes_sound {p r : ℕ} [Fact p.Prime] (F : NatPlane) (x : Fin 2 → ℕ)
    {E : Evaluation} (he : ∀ u v a b, E u v a b = eval ![2^u+a,2^v+b] F)
    (h : passes p E (x 0) (x 1) r = true) :
    modulo p F ∈ pointIdeal (fun i => (x i : ZMod p)) ^ r := by
  let H := (E 0 0 (x 0) (x 1)).log2 + 1
  apply testDigits_sound (h:=H)
  · have hl : E 0 0 (x 0) (x 1) < 2^H := Nat.lt_log2_self
    rw [he, show (![2^0+x 0,2^0+x 1] : Fin 2 → ℕ) = (fun i => 1+x i) by
      funext i; fin_cases i <;> rfl] at hl
    exact hl
  change testDigits p H r (E (H*r) (H*(r+1)) (x 0) (x 1)) = true at h
  rw [he, show (![2^(H*r)+x 0,2^(H*(r+1))+x 1] : Fin 2 → ℕ) = (fun i =>
      (![2^(H*r), 2^(H*(r+1))] : Fin 2 → ℕ) i + x i) by
      funext i; fin_cases i <;> rfl] at h
  exact h

theorem horner_sound {p r : ℕ} [Fact p.Prime] (m : Table) (x : Fin 2 → ℕ)
    (h : passes p (horner m) (x 0) (x 1) r = true) :
    polyTable p m ∈ pointIdeal (fun i => (x i : ZMod p)) ^ r := by
  rw [← modulo_table]
  exact passes_sound _ _ (horner_eq m) h

end Erdos699.JetCover.LineReduction
