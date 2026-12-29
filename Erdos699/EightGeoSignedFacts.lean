module

public import Erdos699.EightGeoSignedCross
public import Erdos699.EightGeoSignedResidual
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Order constraints in either orientation of the triangular array
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.CutGrid
open Finset MvPolynomial Twelve SignedMoment
set_option Elab.async false
set_option maxHeartbeats 2600000

structure Gap where
  a : ℕ
  b : ℕ
  c : ℕ

def Gap.cost (v : Gap) := 26*v.a + 17*v.b + 9*v.c
def Gap.atLine (v : Gap) : ℕ → ℕ
  | 0 => 0
  | 1 => v.a
  | 2 => v.b
  | _ => v.c

structure Pattern where
  d : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  e : ℕ

def Pattern.w (p : Pattern) := 76*p.d - (33*p.a + 77*p.b + 91*p.c + 58*p.e)
def Pattern.row (p : Pattern) : ℕ → ℕ
  | 0 => p.c
  | 1 => p.b
  | 2 => p.e
  | 5 => p.a
  | _ => p.d

def flip (μ : GridPt → ℕ) (side : Bool) (p : GridPt) :=
  μ (p.1,coord side p.1 p.2)

def dir (side b : Bool) := if b then !side else side

def fstRow (μ : GridPt → ℕ) (t : ℕ) : ℕ :=
  Wide.first (range (t+1)) (fun s => μ (t,s))

def sndRow (μ : GridPt → ℕ) (t : ℕ) : ℕ :=
  Wide.second (range (t+1)) (fun s => μ (t,s))

def Vertical (μ : GridPt → ℕ) : Prop :=
  fstRow μ 6 + 2*fstRow μ 3 = 3*fstRow μ 4 ∧
  fstRow μ 7 + 3*fstRow μ 3 = 4*fstRow μ 4 ∧
  sndRow μ 7 + 2*sndRow μ 4 = sndRow μ 3 + 2*sndRow μ 6

def Axis (μ : GridPt → ℕ) (side : Bool) (d : ℕ) (v : Gap) : Prop :=
  (∀ i, i ≤ 3 → mass μ side i + v.atLine i = d) ∧
  (v.a = 0 → v.b = 0 → moment μ side 0 + moment μ side 2 = 2*moment μ side 1) ∧
  (v.a = 0 → v.c = 0 → 2*moment μ side 0 + moment μ side 3 = 3*moment μ side 1) ∧
  (v.b = 0 → v.c = 0 → moment μ side 0 + 2*moment μ side 3 = 3*moment μ side 2) ∧
  (v.a = 0 → v.b = 0 → v.c = 0 →
    sq μ side 0 + 3*sq μ side 2 = 3*sq μ side 1 + sq μ side 3) ∧
  (v.a = 0 → v.b = 0 → v.c = 1 → residualSq μ side = residual μ side ^ 2)

def endpointCost (μ : GridPt → ℕ) :=
  2*(μ (5,0) + μ (5,5)) + 4*(μ (7,0) + μ (7,7))

def gap (u v : Gap) (s : Bool) := if s then v else u

structure Data (μ : GridPt → ℕ) (p : Pattern) (u v : Gap) : Prop where
  row : ∀ t, t < 8 → sectionOrder μ t = p.row t
  vert : Vertical μ
  axis : ∀ s, Axis μ s p.d (gap u v s)
  cap : endpointCost μ + u.cost + v.cost ≤ p.w
  cross : p.w ≤ 10 + u.cost + v.cost →
    ∀ s t i, t ∈ ({3,4,6,7} : Finset ℕ) → i ≤ 2 → (t = 7 → 0 < i) →
    (gap u v s).atLine i = 0 → 1 ≤ μ (7,coord s 7 0) + μ (t,coord s t i)

variable {μ : GridPt → ℕ} {F : Biv} {d : ℕ}

theorem flip_row (μ : GridPt → ℕ) (side : Bool) (t : ℕ) (ht : t < 8) :
    sectionOrder (flip μ side) t = sectionOrder μ t := by
  cases side
  · rfl
  · interval_cases t <;> simp [sectionOrder,flip,coord,sum_range_succ] <;> ring

theorem flip_entry (μ : GridPt → ℕ) (side b : Bool) {t i : ℕ} (hi : i ≤ t) :
    flip μ side (t,coord b t i) = μ (t,coord (dir side b) t i) := by
  cases side <;> cases b <;> simp [flip,coord,dir,Nat.sub_sub_self hi]

theorem flip_part (μ : GridPt → ℕ) (side b : Bool) (i : ℕ) :
    part (flip μ side) b i = part μ (dir side b) i := by
  funext t
  by_cases hi : i ≤ t
  · simp [part,hi,flip_entry μ side b hi]
  · simp [part,hi]

theorem flip_mass (μ : GridPt → ℕ) (side b : Bool) (i : ℕ) :
    mass (flip μ side) b i = mass μ (dir side b) i := by
  simp only [mass,flip_part]

theorem vertical (hf : Prime F) (hd : F.totalDegree = d) (hd2 : 2 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) d) : Vertical μ := by
  obtain ⟨A,B,C,D,E,G,h⟩ := Wide.vertical_moments hf hd hd2
  have each (t : ℕ) (ht : t ∈ ({3,4,6,7} : Finset ℕ)) :
      A ≠ 0 ∧ (fstRow μ t:ℤ)*A = B + t*C ∧
      (sndRow μ t:ℤ)*A^2 = D + t*E + (t:ℤ)^2*G :=
    (h (t:ℤ) (range (t+1)) (fun s => μ (t,s)) (fun s _ => hm (t,s)) (hs t ht)).1
  obtain ⟨hn,a1,a2⟩ := each 3 (by decide)
  obtain ⟨_,b1,b2⟩ := each 4 (by decide)
  obtain ⟨_,c1,c2⟩ := each 6 (by decide)
  obtain ⟨_,d1,d2⟩ := each 7 (by decide)
  simp only [Nat.cast_ofNat] at a1 a2 b1 b2 c1 c2 d1 d2
  refine ⟨Int.ofNat_inj.mp (mul_right_cancel₀ hn ?_),
    Int.ofNat_inj.mp (mul_right_cancel₀ hn ?_),Int.ofNat_inj.mp (mul_right_cancel₀
      (pow_ne_zero 2 hn) ?_)⟩
  · simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,mul_assoc,c1,a1,b1]; ring
  · simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,mul_assoc,d1,a1,b1]; ring
  · simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,mul_assoc,d2,b2,a2,c2]; ring

theorem vertical_flip (hv : Vertical μ) (hs : FullRows (sectionOrder μ) d)
    (side : Bool) : Vertical (flip μ side) := by
  cases side
  · exact hv
  · have h3 := hs 3 (by decide)
    have h4 := hs 4 (by decide)
    have h6 := hs 6 (by decide)
    have h7 := hs 7 (by decide)
    simp [Vertical,fstRow,sndRow,Wide.first,Wide.second,sectionOrder,flip,coord,
      sum_range_succ] at h3 h4 h6 h7 hv ⊢
    omega

theorem axis (hf : Prime F) (hd : F.totalDegree = d) (hd3 : 3 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (side : Bool) (v : Gap) (ha : ∀ i, i ≤ 3 → mass μ side i + v.atLine i = d) :
    Axis μ side d v := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨A,B,C,_,_,_,h⟩ := Wide.graph_moments hf hd hd2 (slope side)
  have ht (i : ℕ) (hi : i ≤ 3) (hv : v.atLine i = 0) :
      A ≠ 0 ∧ (moment μ side i:ℤ)*A = B + offset side i*C := by
    have he := ha i hi
    rw [hv,add_zero] at he
    have hg := (h (offset side i) _ _ (part_jets hm side i) he).1
    exact ⟨hg.1,hg.2.1⟩
  obtain ⟨hn,h0⟩ := ht 0 (by decide) rfl
  refine ⟨ha,?_,?_,?_,?_,?_⟩
  · intro a b
    apply Nat.cast_injective (R:=ℤ)
    apply mul_right_cancel₀ hn
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,mul_assoc,h0,
      (ht 1 (by decide) a).2,(ht 2 (by decide) b).2]
    cases side <;> simp [offset] <;> ring
  · intro a c
    apply Nat.cast_injective (R:=ℤ)
    apply mul_right_cancel₀ hn
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,mul_assoc,h0,
      (ht 1 (by decide) a).2,(ht 3 (by decide) c).2]
    cases side <;> simp [offset] <;> ring
  · intro b c
    apply Nat.cast_injective (R:=ℤ)
    apply mul_right_cancel₀ hn
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,mul_assoc,h0,
      (ht 2 (by decide) b).2,(ht 3 (by decide) c).2]
    cases side <;> simp [offset] <;> ring
  · intro a b c
    apply square_eq hf hd hd2 hm side
    intro i hi
    have h' := ha i hi
    interval_cases i <;> simpa [Gap.atLine,a,b,c] using h'
  · intro a b c
    apply residual_sq hf hd hd3 hm side
    · intro i hi
      have h' := ha i (by omega)
      interval_cases i <;> simpa [Gap.atLine,a,b] using h'
    · have h' := ha 3 (by decide)
      simp only [Gap.atLine,c] at h'
      omega

theorem axis_flip (side b : Bool) {v : Gap} (h : Axis μ (dir side b) d v) :
    Axis (flip μ side) b d v := by
  simpa only [Axis,SignedMoment.residual,residualSq,moment,SignedMoment.sq,mass,flip_part] using h

end Erdos699.Peaks.Eight.Quint.Geo.CutGrid
