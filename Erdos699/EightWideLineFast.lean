module

public import Erdos699.EightWideLineGrid

/-!
# Direct access to graph orders for the finite crossing check

Read each graph from the stored columns. A crossing already carrying
positive order has both unscaled values zero. The horizontal comparison
runs first and can short-circuit at the first unequal product.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxHeartbeats 1200000

def Grid.fastLine (w : Grid) : Bool → ℕ → Row
  | false, 0 => ⟨w.r0.a,w.r1.a,w.r2.a,w.r3.a,w.r4.a,w.r5.a,w.r6.a,w.r7.a⟩
  | false, 1 => ⟨0,w.r1.b,w.r2.b,w.r3.b,w.r4.b,w.r5.b,w.r6.b,w.r7.b⟩
  | false, 2 => ⟨0,0,w.r2.c,w.r3.c,w.r4.c,w.r5.c,w.r6.c,w.r7.c⟩
  | false, 3 => ⟨0,0,0,w.r3.d,w.r4.d,w.r5.d,w.r6.d,w.r7.d⟩
  | false, 4 => ⟨0,0,0,0,w.r4.e,w.r5.e,w.r6.e,w.r7.e⟩
  | false, 5 => ⟨0,0,0,0,0,w.r5.f,w.r6.f,w.r7.f⟩
  | false, 6 => ⟨0,0,0,0,0,0,w.r6.g,w.r7.g⟩
  | false, 7 => ⟨0,0,0,0,0,0,0,w.r7.h⟩
  | true, 0 => ⟨w.r0.a,w.r1.b,w.r2.c,w.r3.d,w.r4.e,w.r5.f,w.r6.g,w.r7.h⟩
  | true, 1 => ⟨0,w.r1.a,w.r2.b,w.r3.c,w.r4.d,w.r5.e,w.r6.f,w.r7.g⟩
  | true, 2 => ⟨0,0,w.r2.a,w.r3.b,w.r4.c,w.r5.d,w.r6.e,w.r7.f⟩
  | true, 3 => ⟨0,0,0,w.r3.a,w.r4.b,w.r5.c,w.r6.d,w.r7.e⟩
  | true, 4 => ⟨0,0,0,0,w.r4.a,w.r5.b,w.r6.c,w.r7.d⟩
  | true, 5 => ⟨0,0,0,0,0,w.r5.a,w.r6.b,w.r7.c⟩
  | true, 6 => ⟨0,0,0,0,0,0,w.r6.a,w.r7.b⟩
  | true, 7 => ⟨0,0,0,0,0,0,0,w.r7.a⟩
  | _, _ => ⟨0,0,0,0,0,0,0,0⟩

theorem Grid.fastLine_eq (w : Grid) (dir : Bool) {i : ℕ} (hi : i < 8) :
    w.fastLine dir i = w.line dir i := by
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  cases dir <;> rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def fastPair (r L : Row) (dir : Bool) (i t m : ℕ) : ℤ × ℤ :=
  if m = 0 then (r.value (height dir i t),L.value (t:ℤ)) else (0,0)

def Grid.pushGraph (w : Grid) (d : ℕ) (dir : Bool) (i : ℕ)
    (tail : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  let L := w.fastLine dir i
  if L.total = d then
    fastPair w.r3 L dir i 3 L.d :: fastPair w.r4 L dir i 4 L.e ::
    fastPair w.r6 L dir i 6 L.g :: fastPair w.r7 L dir i 7 L.h :: tail
  else tail

def Grid.fastAligned (w : Grid) (d : ℕ) (dir : Bool) : Bool :=
  compatible (0,0) (w.pushGraph d dir 0 (w.pushGraph d dir 1 (w.pushGraph d dir 2
    (w.pushGraph d dir 3 (w.pushGraph d dir 4 [])))))

def fastPass (d : ℕ) (w : Grid) : Bool :=
  w.fastAligned d false && w.fastAligned d true && w.fits d

end Erdos699.Peaks.Eight.Quint.Wide
