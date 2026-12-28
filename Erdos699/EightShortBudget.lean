module

public import Erdos699.NineWeight
import Mathlib.Tactic.Ring

/-!
# The weighted Taylor budget for rows seven to nineteen powers apart

Let h be the integral part of log_n m. Assign h+2 conditions at
2, 5 and 7, and h+2-(h mod 3) at 3. The bounds below hold for all
choices of the smaller contribution to each of the four minima.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ShortSpan
open Nine

set_option maxHeartbeats 4000000

def BandBounds (x : Quad) : Prop :=
  700000 ≤ x.a ∧ 555000 ≤ x.b ∧ 610000 ≤ x.c ∧ 610000 ≤ x.d ∧
  1330000 ≤ x.a+x.b ∧ 1450000 ≤ x.a+x.c ∧ 1180000 ≤ x.b+x.c ∧
  1350000 ≤ x.a+x.d ∧ 1265000 ≤ x.c+x.d ∧ 2100000 ≤ x.a+x.c+x.d ∧
  2720000 ≤ x.sum

private theorem four_min {a b c d e f g j t : ℕ}
    (h0 : t ≤ a + b + c + d)
    (h1 : t ≤ a + b + c + j)
    (h2 : t ≤ a + b + g + d)
    (h3 : t ≤ a + b + g + j)
    (h4 : t ≤ a + f + c + d)
    (h5 : t ≤ a + f + c + j)
    (h6 : t ≤ a + f + g + d)
    (h7 : t ≤ a + f + g + j)
    (h8 : t ≤ e + b + c + d)
    (h9 : t ≤ e + b + c + j)
    (h10 : t ≤ e + b + g + d)
    (h11 : t ≤ e + b + g + j)
    (h12 : t ≤ e + f + c + d)
    (h13 : t ≤ e + f + c + j)
    (h14 : t ≤ e + f + g + d)
    (h15 : t ≤ e + f + g + j)
    : t ≤ min a e + min b f + min c g + min d j := by
  rcases le_total a e with u | u <;> rcases le_total b f with v | v <;>
    rcases le_total c g with w | w <;> rcases le_total d j with z | z
  · rw [min_eq_left u, min_eq_left v, min_eq_left w,
      min_eq_left z]
    exact h0
  · rw [min_eq_left u, min_eq_left v, min_eq_left w,
      min_eq_right z]
    exact h1
  · rw [min_eq_left u, min_eq_left v, min_eq_right w,
      min_eq_left z]
    exact h2
  · rw [min_eq_left u, min_eq_left v, min_eq_right w,
      min_eq_right z]
    exact h3
  · rw [min_eq_left u, min_eq_right v, min_eq_left w,
      min_eq_left z]
    exact h4
  · rw [min_eq_left u, min_eq_right v, min_eq_left w,
      min_eq_right z]
    exact h5
  · rw [min_eq_left u, min_eq_right v, min_eq_right w,
      min_eq_left z]
    exact h6
  · rw [min_eq_left u, min_eq_right v, min_eq_right w,
      min_eq_right z]
    exact h7
  · rw [min_eq_right u, min_eq_left v, min_eq_left w,
      min_eq_left z]
    exact h8
  · rw [min_eq_right u, min_eq_left v, min_eq_left w,
      min_eq_right z]
    exact h9
  · rw [min_eq_right u, min_eq_left v, min_eq_right w,
      min_eq_left z]
    exact h10
  · rw [min_eq_right u, min_eq_left v, min_eq_right w,
      min_eq_right z]
    exact h11
  · rw [min_eq_right u, min_eq_right v, min_eq_left w,
      min_eq_left z]
    exact h12
  · rw [min_eq_right u, min_eq_right v, min_eq_left w,
      min_eq_right z]
    exact h13
  · rw [min_eq_right u, min_eq_right v, min_eq_right w,
      min_eq_left z]
    exact h14
  · rw [min_eq_right u, min_eq_right v, min_eq_right w,
      min_eq_right z]
    exact h15

private theorem contribution {h i t A B C X Y Z : ℕ}
    (hA : A ≤ X) (hB : B ≤ Y) (hC : C ≤ Z)
    (hw : t ≤ (h+2-h%3-i)*A + h%3*B + h*C) :
    t ≤ (h+2-h%3-i)*X + h%3*Y + h*Z :=
  hw.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hA)
    (Nat.mul_le_mul_left _ hB)) (Nat.mul_le_mul_left _ hC))

theorem band_budget {x y : Quad} (hx : BandBounds x) (hy : BandBounds y)
    {h i : ℕ} (hl : 7 ≤ h) (hu : h ≤ 19) (hi : i < 3) :
    1000000*(2*h+2+(1+h/3)-i)+10000 ≤
    min ((h+2-i)*x.a) (h*y.a) + min ((h+2-h%3-i)*x.b) (h*y.b) +
    min ((h+2-i)*x.c) (h*y.c) + min ((h+2-i)*x.d) (h*y.d) := by
  unfold BandBounds Quad.sum at hx hy
  have he : h+2-i = h+2-h%3-i + h%3 := by omega
  rw [he]
  apply four_min
  · have hn : 1000000*(2*h+2+(1+h/3)-i)+10000 ≤
        (h+2-h%3-i)*2720000 + h%3*2100000 + h*0 := by omega
    refine (contribution (X:=x.a+x.b+x.c+x.d) (Y:=x.a+x.c+x.d) (Z:=0)
      (by omega) (by omega) (by omega) hn).trans_eq ?_
    ring
  · have hn : 1000000*(2*h+2+(1+h/3)-i)+10000 ≤
        (h+2-h%3-i)*2005000 + h%3*1450000 + h*610000 := by omega
    refine (contribution (X:=x.a+x.b+x.c) (Y:=x.a+x.c) (Z:=y.d)
      (by omega) (by omega) (by omega) hn).trans_eq ?_
    ring
  · have hn : 1000000*(2*h+2+(1+h/3)-i)+10000 ≤
        (h+2-h%3-i)*1940000 + h%3*1350000 + h*610000 := by omega
    refine (contribution (X:=x.a+x.b+x.d) (Y:=x.a+x.d) (Z:=y.c)
      (by omega) (by omega) (by omega) hn).trans_eq ?_
    ring
  · have hn : 1000000*(2*h+2+(1+h/3)-i)+10000 ≤
        (h+2-h%3-i)*1330000 + h%3*700000 + h*1265000 := by omega
    refine (contribution (X:=x.a+x.b) (Y:=x.a) (Z:=y.c+y.d)
      (by omega) (by omega) (by omega) hn).trans_eq ?_
    ring
  · have hn : 1000000*(2*h+2+(1+h/3)-i)+10000 ≤
        (h+2-h%3-i)*2100000 + h%3*2100000 + h*555000 := by omega
    refine (contribution (X:=x.a+x.c+x.d) (Y:=x.a+x.c+x.d) (Z:=y.b)
      (by omega) (by omega) (by omega) hn).trans_eq ?_
    ring
  · have hn : 1000000*(2*h+2+(1+h/3)-i)+10000 ≤
        (h+2-h%3-i)*1450000 + h%3*1450000 + h*1165000 := by omega
    refine (contribution (X:=x.a+x.c) (Y:=x.a+x.c) (Z:=y.b+y.d)
      (by omega) (by omega) (by omega) hn).trans_eq ?_
    ring
  · have hn : 1000000*(2*h+2+(1+h/3)-i)+10000 ≤
        (h+2-h%3-i)*1350000 + h%3*1350000 + h*1180000 := by omega
    refine (contribution (X:=x.a+x.d) (Y:=x.a+x.d) (Z:=y.b+y.c)
      (by omega) (by omega) (by omega) hn).trans_eq ?_
    ring
  · have hn : 1000000*(2*h+2+(1+h/3)-i)+10000 ≤
        (h+2-h%3-i)*700000 + h%3*700000 + h*1820000 := by
          have hm : h%3 = 0 ∨ h%3 = 1 ∨ h%3 = 2 := by omega
          rcases hm with hm|hm|hm <;> omega
    refine (contribution (X:=x.a) (Y:=x.a) (Z:=y.b+y.c+y.d)
      (by omega) (by omega) (by omega) hn).trans_eq ?_
    ring
  · have hn : 1000000*(2*h+2+(1+h/3)-i)+10000 ≤
        (h+2-h%3-i)*1820000 + h%3*1265000 + h*700000 := by omega
    refine (contribution (X:=x.b+x.c+x.d) (Y:=x.c+x.d) (Z:=y.a)
      (by omega) (by omega) (by omega) hn).trans_eq ?_
    ring
  · have hn : 1000000*(2*h+2+(1+h/3)-i)+10000 ≤
        (h+2-h%3-i)*1180000 + h%3*610000 + h*1350000 := by omega
    refine (contribution (X:=x.b+x.c) (Y:=x.c) (Z:=y.a+y.d)
      (by omega) (by omega) (by omega) hn).trans_eq ?_
    ring
  · have hn : 1000000*(2*h+2+(1+h/3)-i)+10000 ≤
        (h+2-h%3-i)*1165000 + h%3*610000 + h*1450000 := by omega
    refine (contribution (X:=x.b+x.d) (Y:=x.d) (Z:=y.a+y.c)
      (by omega) (by omega) (by omega) hn).trans_eq ?_
    ring
  · have hn : 1000000*(2*h+2+(1+h/3)-i)+10000 ≤
        (h+2-h%3-i)*555000 + h%3*0 + h*2100000 := by omega
    refine (contribution (X:=x.b) (Y:=0) (Z:=y.a+y.c+y.d)
      (by omega) (by omega) (by omega) hn).trans_eq ?_
    ring
  · have hn : 1000000*(2*h+2+(1+h/3)-i)+10000 ≤
        (h+2-h%3-i)*1265000 + h%3*1265000 + h*1330000 := by omega
    refine (contribution (X:=x.c+x.d) (Y:=x.c+x.d) (Z:=y.a+y.b)
      (by omega) (by omega) (by omega) hn).trans_eq ?_
    ring
  · have hn : 1000000*(2*h+2+(1+h/3)-i)+10000 ≤
        (h+2-h%3-i)*610000 + h%3*610000 + h*1940000 := by
          have hm : h%3 = 0 ∨ h%3 = 1 ∨ h%3 = 2 := by omega
          rcases hm with hm|hm|hm <;> omega
    refine (contribution (X:=x.c) (Y:=x.c) (Z:=y.a+y.b+y.d)
      (by omega) (by omega) (by omega) hn).trans_eq ?_
    ring
  · have hn : 1000000*(2*h+2+(1+h/3)-i)+10000 ≤
        (h+2-h%3-i)*610000 + h%3*610000 + h*2005000 := by omega
    refine (contribution (X:=x.d) (Y:=x.d) (Z:=y.a+y.b+y.c)
      (by omega) (by omega) (by omega) hn).trans_eq ?_
    ring
  · have hn : 1000000*(2*h+2+(1+h/3)-i)+10000 ≤
        (h+2-h%3-i)*0 + h%3*0 + h*2720000 := by omega
    refine (contribution (X:=0) (Y:=0) (Z:=y.a+y.b+y.c+y.d)
      (by omega) (by omega) (by omega) hn).trans_eq ?_
    ring

end Erdos699.Peaks.Eight.ShortSpan
