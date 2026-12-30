module

public import Erdos699.EightContactLinear
public import Mathlib.Data.Nat.Dist

/-! # Two integral directions at each residue point -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil
open Finset MvPolynomial
set_option Elab.async false

abbrev Dir := ℕ × ℕ
abbrev Field := ℕ → ℕ → ℕ → Dir

def orders (t : ℕ) : ℕ := [6,4,3,9,6,2,4,4].getD t 0

def small (v : Dir) : Prop := 0 < v.1 ∧ v.1 ≤ 1024 ∧ v.2 ≤ 1024

def entry (F : Biv) (t s k i : ℕ) : ℤ :=
  (shiftAt ![(t:ℤ),(s:ℤ)] F).coeff (expPair (k-i) i)

def tangent (F : Biv) (t s k : ℕ) (v : Dir) (z : ℕ) : ℤ :=
  ∑ i ∈ range (k+1), entry F t s k i * (i.choose z : ℤ) *
    (v.1:ℤ)^(k-i) * (v.2:ℤ)^(i-z)

def contact (F : Biv) (t s m : ℕ) (v : Dir) : Prop :=
  ∀ k < m, ∀ z < m-k, tangent F t s k v z = 0

def along (n j t s q : ℕ) (v : Dir) : Prop :=
  Nat.Coprime v.1 q ∧ q^2 ∣ Nat.dist (v.1*(j-s)) (v.2*(n-t))

end Erdos699.Peaks.Eight.Quint.Pencil
