module

public import Erdos699.EightSpanSurplus
public import Erdos699.ProjectedCells

/-!
# Retaining the common surplus in the interpolation budget

For each row add the cell's guaranteed surplus to all four trimmed
coordinates. The two normalized rows gain the same amount. Thus the
overlap and both totals increase by exactly four times the surplus.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Span
open Nine ProfileSpeed.Refined Centered

set_option Elab.async false
set_option maxHeartbeats 2400000

def raise (x : Quad) (d : ℕ) : Quad := ⟨x.a+d,x.b+d,x.c+d,x.d+d⟩

def lower (t : Cell) := floorAt t + extra t

def upper (t : Cell) := ceilingAt t + extra t

def bonus (t : Cell) := 4*extra t + gain (lower t) (upper t)

theorem below {x : Quad} (hx : pairedBounds x)
    (hw : 343999359 ≤ 125*x.sum + 17*high x + 13*pair x) (ht : light x) :
    (raise (trim x) (extra (pairedProfile x))).LE x := by
  have h := extra_le hx hw
  have hs := hx.1
  simp only [Quad.LE,raise,trim,light,Quad.sum] at h ht hs ⊢
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem window {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    let x := levels n
    let t := pairedProfile x
    let z := raise (trim x) (extra t)
    let L := lower t
    let M := upper t
    z.LE x ∧ pairedBounds (trim x) ∧ pairedProfile (trim x) = t ∧
      (⟨L,L,L,L⟩ : Quad).LE z ∧ z.LE ⟨M,M,M,M⟩ := by
  have hx := paired_bounds hij hj hbad
  obtain ⟨ht,hl⟩ := bounds hij hj hbad
  obtain ⟨hsub,hp,hs,heq⟩ := trim_spec hx ht
  have hcell := same_cell hp hx heq
  have hmax := levels_max (n:=n) (by omega)
  have hu := ceiling_spec hp hs
    ⟨hsub.1.trans hmax.1,hsub.2.1.trans hmax.2.1,
      hsub.2.2.1.trans hmax.2.2.1,hsub.2.2.2.trans hmax.2.2.2⟩
  dsimp only at hu
  rw [hcell] at hu
  refine ⟨below hx (weight hij hj hbad) ht, hp, hcell, ?_, ?_⟩
  · exact ⟨Nat.add_le_add_right hl.1 _, Nat.add_le_add_right hl.2.1 _,
      Nat.add_le_add_right hl.2.2.1 _, Nat.add_le_add_right hl.2.2.2 _⟩
  exact ⟨Nat.add_le_add_right hu.1 _, Nat.add_le_add_right hu.2.1 _,
    Nat.add_le_add_right hu.2.2.1 _, Nat.add_le_add_right hu.2.2.2 _⟩

private theorem gain_bound {L M d : ℕ} (_hl : L ≤ M) :
    M*(2350000 + (4*d + gain L M)) ≤ (M-L)*(2350000+4*d) + L*(2470584+4*d) := by
  have he := Nat.mul_div_le (120584*L) M
  unfold gain
  rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add M, Nat.mul_add M,
    Nat.mul_add L,Nat.mul_add L]
  omega

theorem orders {x y z w : Quad} {t : Cell}
    (hz : pairedBounds z) (hw : pairedBounds w)
    (he : pairedProfile z = pairedProfile w)
    (hx : (raise z (extra t)).LE x) (hy : (raise w (extra t)).LE y)
    (hl : let L := lower t; (⟨L,L,L,L⟩ : Quad).LE (raise z (extra t)))
    (hu : let M := upper t; (raise z (extra t)).LE ⟨M,M,M,M⟩) (h : ℕ) :
    ∃ K : ℕ → ℕ, K 2 + K 3 + K 5 + K 7 ≤ 4*h ∧
      (2350000+bonus t)*h ≤ min (K 2*x.a) (h*y.a) + min (K 3*x.b) (h*y.b) +
        min (K 5*x.c) (h*y.c) + min (K 7*x.d) (h*y.d) + 3*lower t := by
  let d := extra t
  have hr (a : Quad) (ha : pairedBounds a) : 2470584+4*d ≤ (raise a d).sum := by
    have h₀ := ha.1
    simp only [Quad.sum,raise] at h₀ ⊢
    omega
  have ho : 2350000+4*d ≤
      min (raise z d).a (raise w d).a + min (raise z d).b (raise w d).b +
      min (raise z d).c (raise w d).c + min (raise z d).d (raise w d).d := by
    have h₀ := paired_overlap hz hw he
    simp only [raise, min_add_add_right]
    omega
  have hlm : lower t ≤ upper t := hl.1.trans hu.1
  have hp : 0 < upper t := ((positive t).trans_le (Nat.le_add_right _ (extra t))).trans_le hlm
  obtain ⟨K,hK,hv⟩ := Exact.four_bounded hp ho (hr z hz) (hr w hw) (gain_bound hlm) hl hu h
  have step {a b c e f g : ℕ} (hab : a ≤ b) (hef : e ≤ f) :
      min (c*a) (g*e) ≤ min (c*b) (g*f) :=
    min_le_min (Nat.mul_le_mul_left _ hab) (Nat.mul_le_mul_left _ hef)
  exact ⟨K,hK,hv.trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (step hx.1 hy.1) (step hx.2.1 hy.2.1))
      (step hx.2.2.1 hy.2.2.1)) (step hx.2.2.2 hy.2.2.2)) _)⟩

end Erdos699.Peaks.Eight.Span
