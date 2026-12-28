module

public import Erdos699.NineWeight
import Mathlib.Tactic.Ring

/-!
# Orders differing by at most two at four primes

A lower bound for each subset sum yields a weighted bound by counting
the common layers and the two extra layers separately. A choice of four
minima is a subset and its complement. For that choice the three degree
inequalities are affine, so checking both ends covers the entire interval.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine

set_option maxHeartbeats 4500000
set_option Elab.async false

structure Mark where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def Mark.flip (s : Mark) : Mark := ⟨!s.a,!s.b,!s.c,!s.d⟩
def Mark.both (s t : Mark) : Mark := ⟨s.a && t.a,s.b && t.b,s.c && t.c,s.d && t.d⟩

def Mark.part (s : Mark) (x : Quad) : ℕ :=
  s.a.toNat*x.a + s.b.toNat*x.b + s.c.toNat*x.c + s.d.toNat*x.d

def readBound (P : List ℕ) (s : Mark) : ℕ :=
  P.getD (s.a.toNat + 2*s.b.toNat + 4*s.c.toNat + 8*s.d.toNat) 0

def Profile (P : List ℕ) (x : Quad) : Prop := ∀ s : Mark, readBound P s ≤ s.part x

def orders (r : ℕ) (u v : Mark) : Quad :=
  ⟨r+u.a.toNat+v.a.toNat, r+u.b.toNat+v.b.toNat,
   r+u.c.toNat+v.c.toNat, r+u.d.toNat+v.d.toNat⟩

def charge (P : List ℕ) (r : ℕ) (u v s : Mark) : ℕ :=
  r * readBound P s + readBound P (s.both u) + readBound P (s.both v)

private theorem bit_and (b c : Bool) : (b && c).toNat = b.toNat*c.toNat := by
  cases b <;> cases c <;> rfl

private theorem charge_le {P : List ℕ} {x : Quad} (hx : Profile P x)
    (r : ℕ) (u v s : Mark) (K : Quad) (hK : orders r u v = K) :
    charge P r u v s ≤ s.part ⟨K.a*x.a,K.b*x.b,K.c*x.c,K.d*x.d⟩ := by
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left r (hx s))
    (hx (s.both u))) (hx (s.both v))).trans_eq ?_
  subst K
  simp only [Mark.both, Mark.part, orders, bit_and]
  ring

def cost (a b d L : ℕ) : ℕ :=
  1000000 * max (1000*a) (max (1000*b+(L+1)) (1000*d+2*(L+1))) + 2000

def testEnd (P Q : List ℕ) (r : ℕ) (u v : Mark) (a b d L : ℕ) (s : Mark) : Bool :=
  decide (cost a b d L ≤ 1000 * charge P r u v s + L * readBound Q s.flip)

def checkAll (P Q : List ℕ) (r : ℕ) (u v : Mark) (a b d L R : ℕ) : Bool :=
  [false,true].all fun i => [false,true].all fun j =>
    [false,true].all fun k => [false,true].all fun l =>
      testEnd P Q r u v a b d L ⟨i,j,k,l⟩ && testEnd P Q r u v a b d R ⟨i,j,k,l⟩

private theorem linear {L R t a b c d : ℕ} (hl : L ≤ t) (hr : t ≤ R)
    (hL : a+L*b ≤ c+L*d) (hR : a+R*b ≤ c+R*d) : a+t*b ≤ c+t*d := by
  rcases le_total b d with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.add_mul, Nat.add_mul]
    have := Nat.mul_le_mul_left k h
    omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Nat.add_mul, Nat.add_mul] at hR
    have := Nat.mul_le_mul_left k h
    omega

private theorem cost_parts {a b d t w : ℕ} :
    cost a b d t ≤ w ↔ (1000000*(1000*a)+2000)+t*0 ≤ w ∧
      (1000000*(1000*b+1)+2000)+t*1000000 ≤ w ∧
      (1000000*(1000*d+2)+2000)+t*2000000 ≤ w := by
  unfold cost
  omega

private theorem middle {P Q : List ℕ} {r a b d L R t : ℕ} {u v : Mark}
    (hv : checkAll P Q r u v a b d L R = true) (hl : L ≤ t) (hr : t ≤ R) (s : Mark) :
    cost a b d t ≤ 1000 * charge P r u v s + t * readBound Q s.flip := by
  have mem (i : Bool) : i ∈ [false,true] := by cases i <;> simp
  obtain ⟨i,j,k,l⟩ := s
  simp only [checkAll, List.all_eq_true] at hv
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (hv i (mem i) j (mem j) k (mem k) l (mem l))
  unfold testEnd at h₁ h₂
  obtain ⟨a₀,b₀,d₀⟩ := cost_parts.mp (of_decide_eq_true h₁)
  obtain ⟨a₁,b₁,d₁⟩ := cost_parts.mp (of_decide_eq_true h₂)
  exact cost_parts.mpr ⟨linear hl hr a₀ a₁, linear hl hr b₀ b₁, linear hl hr d₀ d₁⟩

private theorem pick (c t x y : ℕ) :
    1000 * (decide (1000*c*x ≤ t*y)).toNat * (c*x) +
      t * (!decide (1000*c*x ≤ t*y)).toNat * y = min (1000*c*x) (t*y) := by
  by_cases h : 1000*c*x ≤ t*y
  · simp [h, ← Nat.mul_assoc]
  · simp [h, min_eq_right (le_of_not_ge h)]

theorem triple_budget {P Q : List ℕ} {x y K : Quad} (hx : Profile P x) (hy : Profile Q y)
    {r a b d L R t : ℕ} {u v : Mark} (hK : orders r u v = K)
    (hv : checkAll P Q r u v a b d L R = true) (hl : L ≤ t) (hr : t ≤ R) :
    cost a b d t ≤ min (1000*K.a*x.a) (t*y.a) + min (1000*K.b*x.b) (t*y.b) +
      min (1000*K.c*x.c) (t*y.c) + min (1000*K.d*x.d) (t*y.d) := by
  let s : Mark := ⟨decide (1000*K.a*x.a ≤ t*y.a),decide (1000*K.b*x.b ≤ t*y.b),
    decide (1000*K.c*x.c ≤ t*y.c),decide (1000*K.d*x.d ≤ t*y.d)⟩
  refine ((middle hv hl hr s).trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (charge_le hx r u v s K hK))
    (Nat.mul_le_mul_left _ (hy s.flip)))).trans_eq ?_
  rw [← pick, ← pick, ← pick, ← pick]
  simp only [Mark.part, Mark.flip, s]
  ring

end Erdos699.Peaks.Eight.ShortSpan.Three
