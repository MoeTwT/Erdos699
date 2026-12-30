module

public import Erdos699.EightVariableEstimate
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A simultaneous estimate for all four occupied rows -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled.Together
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 2000000000

def order (v : Quad) (p : GridPt) :=
  if p.1 = 5 then v.a else if p.1 = 1 then v.b else if p.1 = 0 then v.c else
    if p.1 = 2 then v.d else 27

def grid : Finset GridPt := four ∪ gridRow 5 ∪ gridRow 1 ∪ gridRow 0 ∪ gridRow 2

def rows (v : Quad) := 9744 + 6*Multi.triangle v.a + 2*Multi.triangle v.b +
  1*Multi.triangle v.c + 3*Multi.triangle v.d

def cols (d : ℕ) (m v : Quad) := freeColumns d + columns v.a 6 m.a +
  columns v.b 2 m.b + columns v.c 1 m.c + columns v.d 3 m.d

def total (v : Quad) := 672 + 6*(v.a+1) + 2*(v.b+1) + 1*(v.c+1) + 3*(v.d+1)

def charge (v x : Quad) :=
  (v.a+1)*x.a + (v.b+1)*x.b + (v.c+1)*x.c + (v.d+1)*x.d

def valid (d : ℕ) (m v : Quad) (b : ℕ) : Prop :=
  m.a ≤ v.a ∧ m.b ≤ v.b ∧ m.c ≤ v.c ∧ m.d ≤ v.d ∧ d ≤ b ∧ b ≤ 1000 ∧
    rows v ≤ 32000000 ∧ total v ≤ 128000 ∧
    (40000000+25)*rows v <
      (Multi.triangle b - Multi.triangle (b-d))*(40000000-3*b)+cols d m v*(40000000-4100)

instance (d : ℕ) (m v : Quad) (b : ℕ) : Decidable (valid d m v b) := by
  unfold valid
  infer_instance

variable {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (c : Extended.Equation n j 4100 F μ)
include hij hj hbad hr c

private theorem free (v : Quad) :
    Estimate n j μ (order v) four 9744 (freeColumns F.totalDegree) 672 (112*999999) := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have part (i : ℕ) (hi : i ∈ TwentyThree.frees) :=
    row (k:=order v) (by simp [TwentyThree.frees] at hi; omega : i < 8)
      c.hi (raw_section c i) (by
        intro p hp
        obtain ⟨s,_,rfl⟩ := mem_image.mp hp
        simp [TwentyThree.frees] at hi
        rcases hi with rfl|rfl|rfl|rfl <;> simp [order])
      (free_power hij hj hbad hp hi)
  have a := (part 3 (by decide)).join (part 4 (by decide)) (separate (by decide))
  have b := a.join (part 6 (by decide)) (by
    simp only [disjoint_union_left]
    exact ⟨separate (by decide),separate (by decide)⟩)
  exact b.join (part 7 (by decide)) (by
    simp only [disjoint_union_left]
    exact ⟨⟨separate (by decide),separate (by decide)⟩,separate (by decide)⟩)

private theorem paid {m v : Quad} (hm : (occupiedOrders μ).LE m)
    (ha : m.a ≤ v.a) (hb : m.b ≤ v.b) (hc : m.c ≤ v.c) (hd : m.d ≤ v.d) :
    Estimate n j μ (order v) grid (rows v) (cols F.totalDegree m v) (total v)
      (112*999999 + (999998 - (levels n).a)*(v.a+1) + (999998 - (levels n).b)*(v.b+1) +
        (999998 - (levels n).c)*(v.c+1) + (999998 - (levels n).d)*(v.d+1)) := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have hw := (slot_pack hij hj hbad).trans hr
  have e5 := row (k:=order v) (by decide : 5 < 8) ha hm.1
    (by intro p h; obtain ⟨s,_,rfl⟩ := mem_image.mp h; simp [order])
    (occupied_power hij hj hbad hp (p:=2) (by decide) (congrArg Quad.a hw))
  have e1 := row (k:=order v) (by decide : 1 < 8) hb hm.2.1
    (by intro p h; obtain ⟨s,_,rfl⟩ := mem_image.mp h; simp [order])
    (occupied_power hij hj hbad hp (p:=3) (by decide) (congrArg Quad.b hw))
  have e0 := row (k:=order v) (by decide : 0 < 8) hc hm.2.2.1
    (by intro p h; obtain ⟨s,_,rfl⟩ := mem_image.mp h; simp [order])
    (occupied_power hij hj hbad hp (p:=5) (by decide) (congrArg Quad.c hw))
  have e2 := row (k:=order v) (by decide : 2 < 8) hd hm.2.2.2
    (by intro p h; obtain ⟨s,_,rfl⟩ := mem_image.mp h; simp [order])
    (occupied_power hij hj hbad hp (p:=7) (by decide) (congrArg Quad.d hw))
  have A := (free hij hj hbad hr c v).join e5 (by
    simp only [four,disjoint_union_left]
    repeat' first | constructor | exact separate (by decide))
  have B := A.join e1 (by
    simp only [four,disjoint_union_left]
    repeat' first | constructor | exact separate (by decide))
  have C := B.join e0 (by
    simp only [four,disjoint_union_left]
    repeat' first | constructor | exact separate (by decide))
  exact C.join e2 (by
    simp only [four,disjoint_union_left]
    repeat' first | constructor | exact separate (by decide))

omit hij hj hbad hr c in
private theorem slack (x k : ℕ) :
    k * 999998 ≤ (999998-x)*k + k*x := by
  rw [Nat.mul_comm (999998-x),← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Give each occupied row its own order and charge the four free rows once. -/
theorem lower {m v : Quad} {b : ℕ} (hm : (occupiedOrders μ).LE m)
    (hv : valid F.totalDegree m v b) :
    112*999999 + (v.a+1 + (v.b+1) + (v.c+1) + (v.d+1))*999998 <
      70000 + b*1000000 + charge v (levels n) := by
  obtain ⟨h5,h1,h0,h2,hl,hu,hr',hw,hg⟩ := hv
  have e := paid hij hj hbad hr c hm h5 h1 h0 h2
  have hf : Fits grid μ (order v) F.totalDegree b := by
    unfold Fits
    rw [e.rows]
    exact ⟨hr',hg.trans_le (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ e.cols))⟩
  have hx : CyclicEight.highPlacement (residues n 3) :=
    Or.inr (Or.inl hr)
  have htop := variable_product (CyclicEight.high_height_large hij hj hbad hx) hij hj
    c.prime c.hi c.height c.root e.grid (fun p _ => c.upper p) hl hu e.room hf
    (e.weight.le.trans hw)
  have hlt := (Nat.pow_lt_pow_iff_right (by omega : 1 < n)).mp (e.power.trans_lt htop)
  clear * - hlt
  have a := slack (levels n).a (v.a+1)
  have b' := slack (levels n).b (v.b+1)
  have c' := slack (levels n).c (v.c+1)
  have d' := slack (levels n).d (v.d+1)
  unfold charge
  rw [Nat.add_mul _ (v.d+1),Nat.add_mul _ (v.c+1),Nat.add_mul _ (v.b+1)]
  omega

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled.Together
