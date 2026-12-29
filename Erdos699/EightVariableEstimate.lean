module

public import Erdos699.EightVariablePowers
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Combining four complete free rows with one occupied row

Use order 28 at all points of each free row. The occupied row has
its own order K. The cost of removing the leading multiples of F is
paid once, while each of the five rows supplies local multipliers.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2000000000

def four : Finset GridPt := gridRow 3 ∪ gridRow 4 ∪ gridRow 6 ∪ gridRow 7

def freeColumns (d : ℕ) :=
  columns 27 4 d + columns 27 5 d + columns 27 7 d + columns 27 8 d

def plan (t v : ℕ) (p : GridPt) := if p.1 = t then v else 27

variable {t v S : ℕ} {F : Biv} {μ : GridPt → ℕ}
variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad hr

variable (c : Extended.Equation n j 4100 F μ)
include c

omit hij hj hbad hr in
theorem raw_section (i : ℕ) : sectionOrder μ i ≤ F.totalDegree :=
  Wide.vertical_order_le c.prime rfl ((by decide : 2 ≤ 9).trans c.lo) i
    (range (i+1)) (fun s => μ (i,s)) (fun s _ => c.lower (i,s))

private theorem free_pack (ht : t ∉ TwentyThree.frees) (v : ℕ) :
    Estimate n j μ (plan t v) four 9744 (freeColumns F.totalDegree) 672 (112*999999) := by
  have part (i : ℕ) (hi : i ∈ TwentyThree.frees) :=
    row (k:=plan t v) (by simp [TwentyThree.frees] at hi; omega : i < 8)
      c.hi (raw_section c i) (by
        intro p hp
        obtain ⟨s,_,rfl⟩ := mem_image.mp hp
        simp [plan,show i ≠ t from fun h => ht (h ▸ hi)])
      (free_power hij hj hbad hr hi)
  have a := (part 3 (by decide)).join (part 4 (by decide)) (separate (by decide))
  have b := a.join (part 6 (by decide)) (by
    simp only [disjoint_union_left]
    exact ⟨separate (by decide),separate (by decide)⟩)
  exact b.join (part 7 (by decide)) (by
    simp only [disjoint_union_left]
    exact ⟨⟨separate (by decide),separate (by decide)⟩,separate (by decide)⟩)

def valid (d t v S b L : ℕ) : Prop :=
  let r := 9744 + (t+1)*Multi.triangle v
  let a := freeColumns d + columns v (t+1) S
  S ≤ v ∧ d ≤ b ∧ b ≤ 1000 ∧ r ≤ 32000000 ∧ 672+(t+1)*(v+1) ≤ 128000 ∧
    (40000000+25)*r <
      (Multi.triangle b - Multi.triangle (b-d))*(40000000-3*b)+a*(40000000-4100) ∧
    70000+b*1000000+(L-1)*(v+1) ≤ 112*999999+999998*(v+1)

instance (d t v S b L : ℕ) : Decidable (valid d t v S b L) := by
  unfold valid
  dsimp only
  infer_instance

theorem lower {b p L : ℕ} (ht : t ∉ TwentyThree.frees) (hp : p ∈ Erdos699.Peaks.indices 8)
    (hs : slot n p = t) (hm : sectionOrder μ t ≤ S) (h : valid F.totalDegree t v S b L) :
    L ≤ low 9 1000000 n p := by
  obtain ⟨hv,hb,hb',hr',hw,hg,he⟩ := h
  have h₀ : t < 8 := hs ▸ slot_lt n p
  have a := free_pack hij hj hbad hr c ht v
  have u := row (k:=plan t v) h₀ hv hm (by
    intro z hz
    obtain ⟨s,_,rfl⟩ := mem_image.mp hz
    simp [plan]) (occupied_power hij hj hbad hr hp hs)
  have e := a.join u (by
    simp only [four,disjoint_union_left]
    simp [TwentyThree.frees] at ht
    exact ⟨⟨⟨separate (by omega),separate (by omega)⟩,separate (by omega)⟩,separate (by omega)⟩)
  have hf : Fits (four ∪ gridRow t) μ (plan t v) F.totalDegree b := by
    unfold Fits
    rw [e.rows]
    exact ⟨hr',hg.trans_le (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ e.cols))⟩
  have hx : CyclicEight.highPlacement (residues n 3) :=
    hr.imp_right (fun h => h.imp_right Or.inl)
  have htop := variable_product (CyclicEight.high_height_large hij hj hbad hx) hij hj
    c.prime c.hi c.height c.root e.grid (fun p _ => c.upper p) hb hb' e.room hf
    (e.weight.le.trans hw)
  have hlt := (Nat.pow_lt_pow_iff_right (by omega : 1 < n)).mp (e.power.trans_lt htop)
  by_contra! hlow
  have ha : 999998 ≤ (999998 - low 9 1000000 n p) + (L-1) := by omega
  have hb₁ := Nat.mul_le_mul_right (v+1) ha
  rw [add_mul] at hb₁
  clear * - hlt hb₁ he
  omega

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
