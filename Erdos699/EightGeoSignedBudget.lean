module

public import Erdos699.EightContactRows
public import Erdos699.EightGeoSignedPairs
public import Erdos699.EightWideLineMoments
import Mathlib.Tactic.Ring

/-!
# The sharp contact bound in degree twelve

Equality in the degree 87 bound saturates four lines in each of two
directions. The linear combination with weights 4,3,2,1 then leaves only
eleven units for the outer entries.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.Twelve
open MvPolynomial Finset
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option exponentiation.threshold 1000000

def coord (side : Bool) (t i : ℕ) := if side then t-i else i
def slope (side : Bool) : ℤ := if side then 1 else 0
def offset (side : Bool) (i : ℕ) : ℤ := if side then -(i:ℤ) else i
def part (μ : GridPt → ℕ) (side : Bool) (i t : ℕ) :=
  if i ≤ t then μ (t,coord side t i) else 0
def mass (μ : GridPt → ℕ) (side : Bool) (i : ℕ) :=
  ∑ t ∈ range 8, part μ side i t

def cost (μ : GridPt → ℕ) :=
  ∑ t ∈ range 8, ∑ s ∈ range (t+1), μ (t,s) *
    (FlatThree.P87.m t - (FlatThree.P87.axis s + FlatThree.P87.axis (t-s)))

def tail (μ : GridPt → ℕ) :=
  μ (5,0) + μ (5,5) + 2*(μ (6,0) + μ (6,6)) + μ (6,1) + μ (6,5) +
    3*(μ (7,0) + μ (7,7)) + 2*(μ (7,1) + μ (7,6)) + μ (7,2) + μ (7,5)

variable {μ : GridPt → ℕ} {F : Biv} {n j : ℕ}

theorem coords (side : Bool) {i t : ℕ} (hi : i ≤ t) :
    slope side * (t:ℤ) + offset side i = (coord side t i : ℤ) := by
  cases side <;> simp [slope,offset,coord,Nat.cast_sub hi,sub_eq_add_neg]

theorem part_jets
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (side : Bool) (i : ℕ) :
    ∀ t ∈ range 8, ∀ e : Exp2, e 0 + e 1 < part μ side i t →
      (shiftAt ![(t:ℤ),slope side * (t:ℤ) + offset side i] F).coeff e = 0 := by
  intro t _ e h
  by_cases hi : i ≤ t
  · rw [coords side hi]
    rw [part,ite_eq_left hi] at h
    exact hm (t,coord side t i) e h
  · simp [part,hi] at h

theorem cost_le (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = 12) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0) :
    cost μ ≤ 1044 := by
  obtain ⟨G,hg,hne,hk⟩ := signed87 hij hj hn
  have ht := separated (P:=triangleGrid) (μ:=μ) (k:=fun p =>
    FlatThree.P87.m p.1 - (FlatThree.P87.axis p.2 + FlatThree.P87.axis (p.1-p.2)))
    hf (by omega) hz hne (fun p _ => hm p) (by
      intro p hp
      obtain ⟨⟨t,s⟩,hs,rfl⟩ := mem_image.mp hp
      exact hk (t,s) (mem_range.mp (mem_sigma.mp hs).1)
        (Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp hs).2)))
  rw [triangleGrid,sum_image,sum_sigma,hd] at ht
  · exact ht.trans (Nat.mul_le_mul_left 12 hg)
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
    have h₁ : a = c := congrArg Prod.fst he
    have h₂ : b = d := congrArg Prod.snd he
    rw [h₁,h₂]

theorem cost_identity (μ : GridPt → ℕ) :
    cost μ + 35*(mass μ false 0 + mass μ true 0) + 26*(mass μ false 1 + mass μ true 1) +
      17*(mass μ false 2 + mass μ true 2) + 9*(mass μ false 3 + mass μ true 3) =
      91*sectionOrder μ 0 + 77*sectionOrder μ 1 + 58*sectionOrder μ 2 +
      65*sectionOrder μ 3 + 52*sectionOrder μ 4 + 33*sectionOrder μ 5 +
      37*sectionOrder μ 6 + 31*sectionOrder μ 7 +
      2*(μ (5,0)+μ (5,5)) + 4*(μ (7,0)+μ (7,7)) := by
  simp [cost,mass,sectionOrder,sum_range_succ,part,coord,FlatThree.P87.m,FlatThree.P87.axis,
    List.getD]
  ring

theorem tail_identity (μ : GridPt → ℕ) :
    4*(mass μ false 0 + mass μ true 0) + 3*(mass μ false 1 + mass μ true 1) +
      2*(mass μ false 2 + mass μ true 2) + mass μ false 3 + mass μ true 3 =
      8*sectionOrder μ 0 + 7*sectionOrder μ 1 + 6*sectionOrder μ 2 +
      5*sectionOrder μ 3 + 4*sectionOrder μ 4 + 3*sectionOrder μ 5 +
      2*sectionOrder μ 6 + sectionOrder μ 7 + tail μ := by
  simp [tail,mass,sectionOrder,sum_range_succ,part,coord]
  ring

theorem budget (hf : Prime F) (hd : F.totalDegree = 12)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hc : cost μ ≤ 1044) (hs : FullRows (sectionOrder μ) 12)
    (h0 : sectionOrder μ 0 = 3) (h1 : sectionOrder μ 1 = 4)
    (h2 : sectionOrder μ 2 = 4) (h5 : sectionOrder μ 5 = 3) :
    (∀ side i, i ≤ 3 → mass μ side i = 12) ∧
    μ (7,0) = 0 ∧ μ (7,7) = 0 ∧ tail μ = 11 := by
  have hm' (side : Bool) (i : ℕ) : mass μ side i ≤ 12 :=
    Wide.line_order_le hf hd (by decide) _ _ _ _ (part_jets hm side i)
  have ha := cost_identity μ
  have hb := tail_identity μ
  rw [h0,h1,h2,hs 3 (by decide),hs 4 (by decide),h5,hs 6 (by decide),hs 7 (by decide)] at ha hb
  have h00 := hm' false 0
  have h01 := hm' false 1
  have h02 := hm' false 2
  have h03 := hm' false 3
  have h10 := hm' true 0
  have h11 := hm' true 1
  have h12 := hm' true 2
  have h13 := hm' true 3
  refine ⟨?_,by omega⟩
  intro side i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
    cases side <;> omega

end Erdos699.Peaks.Eight.Quint.Geo.Twelve
