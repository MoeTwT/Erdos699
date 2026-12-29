module

public import Erdos699.EightGeoSignedSchema16
public import Erdos699.EightGeoGenus
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Ring

/-!
# Geometric constraints with arbitrary axis deficits in degree sixteen
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.Sixteen
open MvPolynomial Finset Twelve SignedMoment CutGrid
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000

variable {μ : GridPt → ℕ} {F : Biv} {p : Pattern} {n j : ℕ}

theorem parallel (hf : Prime F) (hd : F.totalDegree = 16)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (s : Bool) (u : Loss) (ha : ∀ i, i ≤ 3 → mass μ s i + u.atLine i = 16) :
    Parallel μ s u := by
  have h0 : mass μ s 0 + u.z = 16 := ha 0 (by decide)
  have h1 : mass μ s 1 + u.a = 16 := ha 1 (by decide)
  have h2 : mass μ s 2 + u.b = 16 := ha 2 (by decide)
  have h3 : mass μ s 3 + u.c = 16 := ha 3 (by decide)
  refine ⟨ha,?_,?_,?_,?_,?_⟩
  · intro hz
    apply CutGrid.axis hf hd (by decide) hm s
    intro i hi
    have h := ha i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
    · simp only [Loss.atLine,hz] at h
      exact h
    all_goals exact h
  · intro a b c
    obtain ⟨A,B,K,_,hn,_,h⟩ := lifted hf hd (by decide) hm s ⟨1,by omega⟩
    have e1 := ((h 1).1 (by omega)).1
    have e2 := ((h 2).1 (by omega)).1
    have e3 := ((h 3).1 (by omega)).1
    apply Nat.cast_injective (R:=ℤ)
    apply mul_left_cancel₀ hn
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_add,mul_left_comm A (2:ℤ),
      ← e1,← e2,← e3]
    ring
  · rintro rfl
    dsimp only at h0 h1 h2 h3
    exact missing_zero hf hd (by decide) hm s (by omega) (by omega) (by omega) (by omega)
  · rintro rfl
    dsimp only at h0 h1 h2 h3
    exact missing_one hf hd (by decide) hm s (by omega) (by omega) (by omega) (by omega)
  · rintro rfl
    dsimp only at h0 h1 h2 h3
    exact missing_pair hf hd (by decide) hm s (by omega) (by omega) (by omega) (by omega)

theorem parallel_flip (s b : Bool) {u : Loss} (h : Parallel μ (dir s b) u) :
    Parallel (CutGrid.flip μ s) b u := by
  refine ⟨?_,fun hz => axis_flip s b (h.origin hz),?_,?_,?_,?_⟩
  · simpa only [flip_mass] using h.totals
  · simpa only [moment,flip_part] using h.linear
  · simpa only [residualSq,r0,moment,SignedMoment.sq,flip_part] using h.first
  · simpa only [residualSq,r1,moment,SignedMoment.sq,flip_part] using h.second
  · simpa only [residualSq,r2,r3,moment,SignedMoment.sq,flip_part] using h.pair

theorem energy_flip (hij : 8 < j) (hf : Prime F) (hd : F.totalDegree = 16)
    (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (s : Bool) : Cut.Price.energy (CutGrid.entries (CutGrid.flip μ s)) ≤ 210 := by
  have hn : (n,j) ∉ triangleGrid := by
    intro h
    obtain ⟨⟨t,i⟩,ht,he⟩ := mem_image.mp h
    obtain ⟨ht,hi⟩ := mem_sigma.mp ht
    have hi' : i = j := congrArg Prod.snd he
    have h1 : t < 8 := mem_range.mp ht
    have h2 : i < t+1 := mem_range.mp hi
    omega
  have h := genus_bound (P:=triangleGrid) hf (by omega) hn hz (fun p _ => hm p)
  rw [triangleGrid,sum_image,sum_sigma,hd] at h
  · have hw := Nat.mul_le_mul_left 2 h
    simp only [Finset.mul_sum,Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd] at hw
    have he (f : GridPt → ℕ) : Cut.Price.energy (CutGrid.entries f) =
        ∑ t ∈ range 8, sectionOrder (fun p => f p*(f p-1)) t := by
      simp [Cut.Price.energy,CutGrid.entries,pts,sectionOrder,sum_range_succ,add_assoc]
    rw [he]
    have hv (t : ℕ) (ht : t ∈ range 8) :
        sectionOrder (fun p => CutGrid.flip μ s p*(CutGrid.flip μ s p-1)) t =
        sectionOrder (fun p => μ p*(μ p-1)) t :=
      flip_row (fun p => μ p*(μ p-1)) s t (mem_range.mp ht)
    rw [sum_congr rfl hv]
    exact hw
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
    have h₁ : a = c := congrArg Prod.fst he
    have h₂ : b = d := congrArg Prod.snd he
    rw [h₁,h₂]

end Erdos699.Peaks.Eight.Quint.Geo.Sixteen
