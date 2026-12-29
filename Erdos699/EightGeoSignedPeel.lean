module

public import Erdos699.EightGeoSignedForms

/-! # Checking a functional on restrictions with specified roots -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.CrossLines
open Polynomial Finset
set_option Elab.async false
set_option maxHeartbeats 1600000

def Form.test (f : Form) (d : ℕ) : List ℤ → Bool
  | [] => f.zero d
  | z::zs => if d = 0 then false else (f.lower z).test (d-1) zs

noncomputable def rootsProduct (s : List ℤ) : Polynomial ℤ :=
  (s.map fun z => X-C z).prod

theorem test_ok {d : ℕ} {f : Form} {s : List ℤ} (ht : f.test d s = true)
    {P : Polynomial ℤ} (hz : P ≠ 0) (hd : P.natDegree ≤ d)
    (hp : rootsProduct s ∣ P) : f.act d P = 0 := by
  induction s generalizing d f P with
  | nil => exact zero_act ht P hd
  | cons z s ih =>
    cases d with
    | zero => simp [Form.test] at ht
    | succ d =>
      simp only [rootsProduct,List.map_cons,List.prod_cons] at hp
      obtain ⟨Q,rfl⟩ := hp
      rw [mul_assoc] at hz hd ⊢
      have hQ := right_ne_zero_of_mul hz
      rw [natDegree_mul (X_sub_C_ne_zero z) hQ,natDegree_X_sub_C] at hd
      have hle : (rootsProduct s * Q).natDegree ≤ d := by unfold rootsProduct; omega
      simp only [Form.test,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] at ht
      change f.act (d+1) ((X-C z)*(rootsProduct s * Q)) = 0
      rw [lower_act _ _ hle]
      exact ih ht hQ hle (dvd_mul_right _ _)

def roots (k : ℕ) (m : ℕ → ℕ) :=
  (List.range k).flatMap fun i => List.replicate (m i) (i:ℤ)

theorem roots_product (k : ℕ) (m : ℕ → ℕ) :
    rootsProduct (roots k m) = Line.factors (range k) m := by
  induction k with
  | zero => simp [roots,rootsProduct,Line.factors]
  | succ k ih =>
    unfold rootsProduct roots Line.factors at ih ⊢
    rw [List.range_succ,List.flatMap_append,List.map_append,List.prod_append,ih,prod_range_succ]
    simp

end Erdos699.Peaks.Eight.Quint.Geo.CrossLines
