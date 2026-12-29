module

public import Erdos699.WindowFloor
public import Erdos699.EightExactBudget
import all Erdos699.WindowFloor

/-!
# Removing the common excess of the four levels

The three differences determining a cell are invariant under common
translation. Subtract the integral part of the mean excess above the
required total. This keeps the total within three of its lower bound,
and the upper half of the frame now bounds every donor in that cell.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Centered
open Nine ProfileCover ProfileSpeed.Refined

set_option maxHeartbeats 3000000
set_option Elab.async false
set_option maxRecDepth 16000

def trim (x : Quad) : Quad :=
  let d := (x.sum - 2470584)/4
  ⟨x.a-d, x.b-d, x.c-d, x.d-d⟩

/-- Enough to remove the same excess from every coordinate. -/
def light (x : Quad) : Prop :=
  x.a + x.b + x.c ≤ 2470584 ∧ x.a + x.b + x.d ≤ 2470584 ∧
  x.a + x.c + x.d ≤ 2470584 ∧ x.b + x.c + x.d ≤ 2470584

theorem trim_spec {x : Quad} (hx : pairedBounds x) (ht : light x) :
    (trim x).LE x ∧ pairedBounds (trim x) ∧ (trim x).sum ≤ 2470587 ∧
    axes (trim x) = axes x := by
  simp only [light, trim, pairedBounds, Quad.LE, Quad.sum, axes, Prod.mk.injEq] at *
  refine ⟨⟨by omega,by omega,by omega,by omega⟩,
    ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩,
    by omega,by omega,by omega,by omega⟩

theorem same_cell {x y : Quad} (hx : pairedBounds x) (hy : pairedBounds y)
    (he : axes x = axes y) : pairedProfile x = pairedProfile y := by
  rw [pairedProfile, pairedProfile, dite_eq_left hx, dite_eq_left hy]
  generalize_proofs
  congr 1
  simp only [he]

def ceilingAt (t : Cell) : ℕ :=
  let r := reconstructed t
  min 1000000 ((max (max r.a r.b) (max r.c r.d) + 3)/4)

/-- This ceiling applies to the translated vector. An individual
untranslated level may be larger. -/
theorem ceiling_spec {x : Quad} (hp : pairedBounds x)
    (hs : x.sum ≤ 2470587) (hu : x.LE ⟨999999,999999,999999,999999⟩) :
    let M := ceilingAt (pairedProfile x)
    x.LE ⟨M,M,M,M⟩ := by
  obtain ⟨ha,hb,hc,hd⟩ := WindowCaps.upper hp
  let r := reconstructed (pairedProfile x)
  let u := max (max r.a r.b) (max r.c r.d)
  have one {a v : ℕ} (h : 4*a + 2470584 ≤ x.sum + v)
      (hv : v ≤ u) (hb : a ≤ 999999) : a ≤ min 1000000 ((u+3)/4) := by
    clear * - hs h hv hb
    omega
  exact ⟨one ha ((le_max_left _ _).trans (le_max_left _ _)) hu.1,
    one hb ((le_max_right _ _).trans (le_max_left _ _)) hu.2.1,
    one hc ((le_max_left _ _).trans (le_max_right _ _)) hu.2.2.1,
    one hd ((le_max_right _ _).trans (le_max_right _ _)) hu.2.2.2⟩

def gain (L M : ℕ) := (120584*L)/M

theorem orders {x y z : Quad} {L M : ℕ} (hz : pairedBounds z) (hy : pairedBounds y)
    (he : pairedProfile z = pairedProfile y) (hsub : z.LE x) (hm : 0 < M)
    (hl : (⟨L,L,L,L⟩ : Quad).LE z) (hu : z.LE ⟨M,M,M,M⟩) (h : ℕ) :
    ∃ K : ℕ → ℕ, K 2 + K 3 + K 5 + K 7 ≤ 4*h ∧
      (2350000+gain L M)*h ≤ min (K 2*x.a) (h*y.a) + min (K 3*x.b) (h*y.b) +
        min (K 5*x.c) (h*y.c) + min (K 7*x.d) (h*y.d) + 3*L := by
  have hL := hl.1.trans hu.1
  have hgain : M*(2350000+gain L M) ≤ (M-L)*2350000 + L*2470584 := by
    have hq := Nat.mul_div_le (120584*L) M
    unfold gain
    rw [mul_add]
    omega
  obtain ⟨K,hK,hv⟩ := Exact.four_bounded hm (paired_overlap hz hy he) hz.1 hy.1 hgain hl hu h
  have step {a b c d : ℕ} (hab : a ≤ b) : min (c*a) d ≤ min (c*b) d :=
    min_le_min (Nat.mul_le_mul_left _ hab) le_rfl
  exact ⟨K,hK,hv.trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (step hsub.1) (step hsub.2.1)) (step hsub.2.2.1))
    (step hsub.2.2.2)) _)⟩

end Erdos699.Peaks.Eight.Centered
