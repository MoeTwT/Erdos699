module

public import Erdos699.EightCuts237Third
public import Erdos699.EightJointSlots
public import Erdos699.NineCase3120Rows1
public import Erdos699.NineCase3120Rows2

/-!
# Capped inequalities for position pattern 7120
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Joint7120.Part3
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def cut45 : Row := ⟨⟨1,1,0,1⟩, ⟨560746,888764,0,892056⟩, 2303986⟩

theorem bound45 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut45.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 560746 + min (low 9 1000000 n 3) 888764 + min (low 9 1000000 n 7) 892056 < 2303986 :=
    Erdos699.Peaks.Eight.Grid.StrongerThird.cut17 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  clear hn
  simp only [cut45, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut46 : Row := ⟨⟨0,1,1,1⟩, ⟨0,795234,338908,819522⟩, 1933121⟩

theorem bound46 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut46.holds (levels n) := by
  have source : min (low 9 1000000 n 5) 338908 + min (low 9 1000000 n 7) 819522 +
      min (2 * low 9 1000000 n 3) 1590469 < 2707811 :=
    hn.joint Nine.Rows.c3120r7 Nine.Rows.c3120r7_numeric Nine.Rows.c3120r7_common
      (fun _ => Or.inr rfl)
  have h : min (low 9 1000000 n 3) 795234 + min (low 9 1000000 n 5) 338908 + min (low 9 1000000 n 7) 819522 < 1933121 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut46, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut47 : Row := ⟨⟨0,1,1,1⟩, ⟨0,795234,338908,789522⟩, 1918121⟩

theorem bound47 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut47.holds (levels n) := by
  have source : min (low 9 1000000 n 5) 338908 + min (low 9 1000000 n 7) 819522 +
      min (2 * low 9 1000000 n 3) 1590469 < 2707811 :=
    hn.joint Nine.Rows.c3120r7 Nine.Rows.c3120r7_numeric Nine.Rows.c3120r7_common
      (fun _ => Or.inr rfl)
  have h : min (low 9 1000000 n 3) 795234 + min (low 9 1000000 n 5) 338908 + min (low 9 1000000 n 7) 789522 < 1918121 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut47, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut48 : Row := ⟨⟨0,1,1,1⟩, ⟨0,891380,338710,891586⟩, 2068953⟩

theorem bound48 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut48.holds (levels n) := by
  have source : min (low 9 1000000 n 5) 368710 + min (low 9 1000000 n 7) 891586 +
      min (2 * low 9 1000000 n 3) 1782760 < 2907609 :=
    hn.joint Nine.Rows.c3120r10 Nine.Rows.c3120r10_numeric Nine.Rows.c3120r10_common
      (fun _ => Or.inr rfl)
  have h : min (low 9 1000000 n 3) 891380 + min (low 9 1000000 n 5) 338710 + min (low 9 1000000 n 7) 891586 < 2068953 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut48, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut49 : Row := ⟨⟨0,1,1,1⟩, ⟨0,812285,317327,757336⟩, 1886886⟩

theorem bound49 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut49.holds (levels n) := by
  have source : min (low 9 1000000 n 5) 317327 + min (low 9 1000000 n 7) 767336 +
      min (2 * low 9 1000000 n 3) 1624571 < 2699109 :=
    hn.joint Nine.Rows.c3120r24 Nine.Rows.c3120r24_numeric Nine.Rows.c3120r24_common
      (fun _ => Or.inr rfl)
  have h : min (low 9 1000000 n 3) 812285 + min (low 9 1000000 n 5) 317327 + min (low 9 1000000 n 7) 757336 < 1886886 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut49, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

end Erdos699.Peaks.Eight.Joint7120.Part3
