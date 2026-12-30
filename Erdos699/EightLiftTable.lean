module

public import Erdos699.EightLiftPrice
public import Erdos699.EightJoint76
public import Erdos699.EightLiftDeficit

/-! # A weighted cover using five differences and the degree 76 witness

The finite table certifies local multiplicities, independently of n and j.
Only fourteen cells need a contribution beyond the three base factors.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.LiftDigit.Joint76
open Finset Slots Residual
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1200000000

def row (t : ℕ) := [91,77,58,61,46,33,33,28].getD t 0

def left (s : ℕ) := [34,23,13,6].getD s 0

def right (s : ℕ) := [32,22,12,5].getD s 0

def slope (l : ℕ) := [0,0,0,0,0,1,5,5,6,1].getD l 0

def need (t s : ℕ) := bonus left right slope t s

def loss (n j : ℕ) := deficit n j left right slope

def stock (n j : ℕ) := frame n j left right slope

theorem triangle :
    ∀ t ∈ range 8, ∀ s ∈ range (t+1), row t ≤ targetOrder left right slope t s + jet t s := by
  decide +kernel

theorem active :
    ∀ t ∈ range 8, ∀ s ∈ range (t+1),
      0 < need t s ↔ s < 4 ∧ t-s < 4 ∧ s ≤ t-s+2 ∧ t-s ≤ s+2 := by
  decide +kernel

theorem stock_bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) :
    stock n j ≤ n^165 :=
  frame_le (A:=76) (B:=71) (D:=18) hij hj
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

variable {n j Z : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem comparison (hz : 0 < Z) (hpay : paid n j Z left right slope) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^2000013 * n^76 * (stock n j * Z) ∧
      ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
        row t * depth n 8 p ≤ F.factorization p := by
  have hn := CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))
  obtain ⟨G,hpos,hb,hg⟩ := witness hij hj hn
  have hf := Nat.mul_pos (Nat.mul_pos (frame_pos hij hj hbad left right slope) hz) hpos
  refine ⟨_,hf,?_,weighted_prime_bound hij hj hbad triangle hg hpay hf⟩
  rw [Nat.mul_comm _ G]
  exact Nat.mul_le_mul_right _ hb

end Erdos699.Peaks.Eight.LiftDigit.Joint76
