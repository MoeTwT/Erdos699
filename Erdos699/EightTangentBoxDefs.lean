module

public import Erdos699.EightTangentCore
import Mathlib.Data.Finset.Image

/-! # The two kinds of equations in the degree-27 contact system

A row is (t,s,k,u,z).  At order k, either all k+1 coefficients
are set to zero (u = 2), or each direction gets orders 0 through
m-k-1 (u = 0,1). We retain a list to price the equations separately.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil
open Finset MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 1100000

abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

def rowTail (t k : ℕ) : List (ℕ × ℕ) :=
  if k+1 ≤ 2*(orders t-k) then
    (List.range (k+1)).map fun i => (2,i)
  else
    (List.range 2).flatMap fun u => (List.range (orders t-k)).map fun z => (u,z)

def rowList : List Row :=
  (List.range 8).flatMap fun t =>
    (List.range (t+1)).flatMap fun s =>
      (List.range (orders t)).flatMap fun k =>
        (rowTail t k).map fun w => (t,s,k,w)

def rows : Finset Row := rowList.toFinset

def functional (V : Field) (R : Row) (F : Biv) : ℤ :=
  let (t,s,k,u,z) := R
  if u = 2 then entry F t s k z else tangent F t s k (V t s u) z

def M (V : Field) (d : Exp2) (R : Row) := functional V R (monomial d 1)

variable {t s k u z i : ℕ}

theorem mem_rows :
    (t,s,k,u,z) ∈ rows ↔ t < 8 ∧ s ≤ t ∧ k < orders t ∧
      (if k+1 ≤ 2*(orders t-k) then u = 2 ∧ z ≤ k else u < 2 ∧ z < orders t-k) := by
  have h : (t,s,k,u,z) ∈ rows ↔ t < 8 ∧ s ≤ t ∧ k < orders t ∧ (u,z) ∈ rowTail t k := by
    simp [rows, rowList, List.mem_flatMap, Nat.lt_succ_iff, and_assoc, and_left_comm,
      and_comm]
  rw [h, rowTail]
  split <;> simp [List.mem_flatMap, Nat.lt_succ_iff, eq_comm, and_comm]

theorem entry_mem (ht : t < 8) (hs : s ≤ t) (hk : k < orders t)
    (hb : k+1 ≤ 2*(orders t-k)) (hi : i ≤ k) : (t,s,k,2,i) ∈ rows :=
  mem_rows.mpr ⟨ht,hs,hk,by rw [ite_eq_left hb]; exact ⟨rfl,hi⟩⟩

theorem tangent_mem (ht : t < 8) (hs : s ≤ t) (hk : k < orders t)
    (hb : ¬ k+1 ≤ 2*(orders t-k)) (hu : u < 2) (hz : z < orders t-k) :
    (t,s,k,u,z) ∈ rows :=
  mem_rows.mpr ⟨ht,hs,hk,by rw [ite_eq_right hb]; exact ⟨hu,hz⟩⟩

end Erdos699.Peaks.Eight.Quint.Pencil
