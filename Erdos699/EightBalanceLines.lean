module

public import Erdos699.EightBalancedPrice
public import Erdos699.EightShapePrices25
public import Erdos699.EightHighTotal5102
import Mathlib.Tactic.Ring

/-! # Exact nonnegative combinations of row and arithmetic inequalities -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

structure Line where
  v : Quad
  k : ℕ

def Line.plus (p q : Line) : Line :=
  ⟨⟨p.v.a+q.v.a,p.v.b+q.v.b,p.v.c+q.v.c,p.v.d+q.v.d⟩,p.k+q.k⟩

def Line.times (p : Line) (a : ℕ) : Line :=
  ⟨⟨a*p.v.a,a*p.v.b,a*p.v.c,a*p.v.d⟩,a*p.k⟩

def Lo (x : Quad) (p : Line) : Prop := p.k ≤ p.v.dot x

def Hi (x : Quad) (p : Line) : Prop := p.v.dot x ≤ p.k

variable {x : Quad} {p q : Line}

private theorem add_value (p q : Line) (x : Quad) :
    (p.plus q).v.dot x = p.v.dot x + q.v.dot x := by
  simp only [Line.plus,Quad.dot]
  ring

private theorem mul_value (p : Line) (a : ℕ) (x : Quad) :
    (p.times a).v.dot x = a * p.v.dot x := by
  simp only [Line.times,Quad.dot]
  ring

theorem Lo.plus (hp : Lo x p) (hq : Lo x q) : Lo x (p.plus q) := by
  unfold Lo
  rw [add_value]
  exact Nat.add_le_add hp hq

theorem Hi.plus (hp : Hi x p) (hq : Hi x q) : Hi x (p.plus q) := by
  unfold Hi
  rw [add_value]
  exact Nat.add_le_add hp hq

theorem Lo.times (hp : Lo x p) (a : ℕ) : Lo x (p.times a) := by
  unfold Lo
  rw [mul_value]
  exact Nat.mul_le_mul_left _ hp

theorem Hi.times (hp : Hi x p) (a : ℕ) : Hi x (p.times a) := by
  unfold Hi
  rw [mul_value]
  exact Nat.mul_le_mul_left _ hp

theorem Lo.clash (hp : Lo x p) (hq : Hi x q) (h : p.v.LE q.v ∧ q.k < p.k) : False := by
  have he (w : Quad) : w.dot x = x.dot w := by unfold Quad.dot; ring
  have hu : p.v.dot x ≤ q.v.dot x := by
    rw [he p.v,he q.v]
    exact Quad.dot_mono _ h.1
  exact (Nat.not_le_of_gt h.2) (Nat.le_trans hp (hu.trans hq))

theorem Applies.lower {s : Rows} (ha : Applies s x) (m : Rows) (hc : totalCost s m ≤ 460) :
    Lo x ⟨weights s m, totalCredit s m - 840*29000136⟩ :=
  Nat.sub_le_iff_le_add'.mpr (ha m hc)

theorem Lo.reduce (hp : Lo x p) (v : Quad) (k a : ℕ)
    (h : p.v = (Line.times ⟨v,k⟩ a).v ∧ 0 < k ∧ a*(k-1) < p.k) : k ≤ v.dot x := by
  by_contra! hl
  have hu : p.v.dot x ≤ a*(k-1) := by
    rw [h.1,mul_value]
    exact Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt hl)
  exact (Nat.not_le_of_gt h.2.2) (Nat.le_trans hp hu)

structure Bounds (x : Quad) : Prop where
  p0 : Hi x ⟨⟨1,1,1,1⟩,2870500⟩
  p1 : Hi x ⟨⟨2,3,3,2⟩,7167500⟩
  p2 : Hi x ⟨⟨33,77,91,58⟩,185750000⟩
  p3 : Hi x ⟨⟨1,5,5,2⟩,9419999⟩
  p4 : Hi x ⟨⟨2,5,5,1⟩,9419499⟩
  p5 : Hi x ⟨⟨1,2,5,5⟩,9419499⟩

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (ht : strongCount n j = 25)
include hij hj hbad hr ht

omit ht in
theorem bounds : Bounds (levels n) := by
  obtain ⟨h0,h1⟩ := PeakBoundary.sharper5102 hij hj hbad hr
  obtain ⟨_,h2⟩ := PeakBoundary.high_total5102 hij hj hbad hr
  obtain ⟨_,h3,h4,h5⟩ := PeakBoundary.free18_5102 hij hj hbad hr
  clear * - h0 h1 h2 h3 h4 h5
  simp only [Quad.sum] at h0 h1
  constructor <;> simp only [Hi,Quad.dot] <;> omega

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
