module

public import Erdos699.EightFocused
public import Erdos699.EightEarlySides2016
public import Erdos699.EightEarlySides1620
public import Erdos699.EightEarlySides6012
public import Erdos699.EightProduct0112
public import Erdos699.EightProduct1002
public import Erdos699.EightProduct1220
public import Erdos699.EightProduct2021
public import Erdos699.EightEarlySides1602
public import Erdos699.EightEarlyRoad2120

/-!
# The remaining placements after the additional interpolation tests
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option maxHeartbeats 24000000
set_option maxRecDepth 60000
set_option synthInstance.maxSize 8192

def concentrated : List Quad :=
  focused.filter fun w => decide (
    w ∉ Sides2016.excluded ∧
    w ∉ Sides1620.excluded ∧
    w ∉ Sides6012.excluded ∧
    w ∉ Product0112.excluded ∧
    w ∉ Product1002.excluded ∧
    w ∉ Product1220.excluded ∧
    w ∉ Product2021.excluded ∧
    w ∉ Sides1602.excluded ∧
    w ∉ Road2120.excluded)

theorem concentrated_length : concentrated.length = 91 := by decide +kernel

theorem concentrated_cover {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    Quad.pack pos ∈ concentrated := by
  refine List.mem_filter.mpr ⟨focused_cover hij hj hbad ht hd, decide_eq_true ?_⟩
  exact ⟨Sides2016.impossible hij hj hbad ht hd,
    Sides1620.impossible hij hj hbad ht hd,
    Sides6012.impossible hij hj hbad ht hd,
    Product0112.impossible hij hj hbad ht hd,
    Product1002.impossible hij hj hbad ht hd,
    Product1220.impossible hij hj hbad ht hd,
    Product2021.impossible hij hj hbad ht hd,
    Sides1602.impossible hij hj hbad ht hd,
    Road2120.impossible hij hj hbad ht hd⟩

def shared := concentrated.filter fun w =>
  decide (w.a = w.b ∨ w.a = w.c ∨ w.a = w.d ∨ w.b = w.c ∨ w.b = w.d ∨ w.c = w.d)

theorem shared_eq : shared =
    [⟨2,0,0,1⟩, ⟨2,1,1,0⟩] := by decide +kernel

end Erdos699.Peaks.Eight
