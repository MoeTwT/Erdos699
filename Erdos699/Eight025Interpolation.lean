module

public import Erdos699.EightFirst
public import Erdos699.EightEarlyFlatThreePoly87
public import Erdos699.EightEarlyTrimSevenPoly118

/-!
# Single-row interpolation for 2015, 5102 and 1025

The degree-87 and degree-118 certificates both apply at positions 0, 1, 2, 5.
Their four multiplicities sum to 259 and 382 respectively. The exact bounds
include this rounding loss and the coefficient loss from `numerical`.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

private theorem degree87_lower {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    {w : Quad} (hw : Quad.pack pos = w) (hs : (w.map FlatThree.P87.m).sum = 259) :
    182999683 ≤ (w.map FlatThree.P87.m).dot (levels n) := by
  obtain ⟨F,hF,hb,hv⟩ := FlatThree.P87.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=444) (E:=183) (C:=5899) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw, hs] at hl
  clear * - hl
  omega

theorem Ord2015.main_exact {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨2,0,1,5⟩) :
    182999683 ≤ Quad.dot ⟨58,91,77,33⟩ (levels n) :=
  degree87_lower hij hj hbad ht hd hw (by decide +kernel)

theorem Ord2015.main_bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨2,0,1,5⟩) :
    182998000 ≤ Quad.dot ⟨58,91,77,33⟩ (levels n) :=
  le_trans (by decide : 182998000 ≤ 182999683) (Ord2015.main_exact hij hj hbad ht hd hw)

theorem Ord5102.main_exact {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨5,1,0,2⟩) :
    182999683 ≤ Quad.dot ⟨33,77,91,58⟩ (levels n) :=
  degree87_lower hij hj hbad ht hd hw (by decide +kernel)

theorem Ord5102.main_bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨5,1,0,2⟩) :
    182998000 ≤ Quad.dot ⟨33,77,91,58⟩ (levels n) :=
  le_trans (by decide : 182998000 ≤ 182999683) (Ord5102.main_exact hij hj hbad ht hd hw)

theorem Ord1025.main_exact {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨1,0,2,5⟩) :
    182999683 ≤ Quad.dot ⟨77,91,58,33⟩ (levels n) :=
  degree87_lower hij hj hbad ht hd hw (by decide +kernel)

theorem Ord1025.main_bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨1,0,2,5⟩) :
    182998000 ≤ Quad.dot ⟨77,91,58,33⟩ (levels n) :=
  le_trans (by decide : 182998000 ≤ 182999683) (Ord1025.main_exact hij hj hbad ht hd hw)

private theorem degree118_lower {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    {w : Quad} (hw : Quad.pack pos = w) (hs : (w.map TrimSeven.P118.m).sum = 382) :
    265999545 ≤ (w.map TrimSeven.P118.m).dot (levels n) := by
  obtain ⟨F,hF,hb,hv⟩ := TrimSeven.P118.witness hij hj
  have hl := numerical (M:=670) (E:=266) (C:=7396) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw, hs] at hl
  clear * - hl
  omega

theorem Ord5102.trim_exact {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨5,1,0,2⟩) :
    265999545 ≤ Quad.dot ⟨55,116,110,101⟩ (levels n) :=
  degree118_lower hij hj hbad ht hd hw (by decide +kernel)

theorem Ord5102.trim_bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨5,1,0,2⟩) :
    265998000 ≤ Quad.dot ⟨55,116,110,101⟩ (levels n) :=
  le_trans (by decide : 265998000 ≤ 265999545) (Ord5102.trim_exact hij hj hbad ht hd hw)

theorem Ord1025.trim_exact {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨1,0,2,5⟩) :
    265999545 ≤ Quad.dot ⟨116,110,101,55⟩ (levels n) :=
  degree118_lower hij hj hbad ht hd hw (by decide +kernel)

theorem Ord1025.trim_bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨1,0,2,5⟩) :
    265998000 ≤ Quad.dot ⟨116,110,101,55⟩ (levels n) :=
  le_trans (by decide : 265998000 ≤ 265999545) (Ord1025.trim_exact hij hj hbad ht hd hw)

end Erdos699.Peaks.Eight
