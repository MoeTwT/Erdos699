module

public import Erdos699.EightGenusFrame
import Mathlib.Tactic.Ring

/-!
# Geometric constraints with arbitrary axis deficits in degree at least three
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced
open MvPolynomial Finset Twelve SignedMoment CutGrid
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000

variable {μ : GridPt → ℕ} {F : Biv} {p : Pattern} {n j d : ℕ}

theorem parallel (hf : Prime F) (hd : F.totalDegree = d) (hd3 : 3 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (s : Bool) (u : Loss) (ha : ∀ i, i ≤ 3 → mass μ s i + u.atLine i = d) :
    Parallel d μ s u := by
  have h0 : mass μ s 0 + u.z = d := ha 0 (by decide)
  have h1 : mass μ s 1 + u.a = d := ha 1 (by decide)
  have h2 : mass μ s 2 + u.b = d := ha 2 (by decide)
  have h3 : mass μ s 3 + u.c = d := ha 3 (by decide)
  refine ⟨ha,?_,?_,?_,?_,?_⟩
  · intro hz
    apply CutGrid.axis hf hd hd3 hm s
    intro i hi
    have h := ha i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
    · simp only [Loss.atLine,hz] at h
      exact h
    all_goals exact h
  · intro a b c
    obtain ⟨A,B,K,_,hn,_,h⟩ := lifted hf hd hd3 hm s ⟨1,by omega⟩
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
    exact missing_zero hf hd hd3 hm s (by omega) (by omega) (by omega) (by omega)
  · rintro rfl
    dsimp only at h0 h1 h2 h3
    exact missing_one hf hd hd3 hm s (by omega) (by omega) (by omega) (by omega)
  · rintro rfl
    dsimp only at h0 h1 h2 h3
    exact missing_two hf hd hd3 hm s (by omega) (by omega) (by omega) (by omega)

theorem parallel_flip (s b : Bool) {u : Loss} (h : Parallel d μ (dir s b) u) :
    Parallel d (CutGrid.flip μ s) b u := by
  refine ⟨?_,fun hz => axis_flip s b (h.origin hz),?_,?_,?_,?_⟩
  · simpa only [flip_mass] using h.totals
  · simpa only [moment,flip_part] using h.linear
  · simpa only [residualSq,r0,moment,SignedMoment.sq,flip_part] using h.first
  · simpa only [residualSq,r1,moment,SignedMoment.sq,flip_part] using h.second
  · simpa only [residualSq,r2,moment,SignedMoment.sq,flip_part] using h.third

theorem sum_flip (f : GridPt → ℕ) (s : Bool) :
    (∑ p ∈ triangleGrid, CutGrid.flip f s p) = ∑ p ∈ triangleGrid, f p := by
  rw [Cut.Price.grid_sum,Cut.Price.grid_sum]
  exact sum_congr rfl (fun t ht => flip_row f s t (mem_range.mp ht))

theorem support_flip (s : Bool) :
    Cut.Price.support (CutGrid.entries (CutGrid.flip μ s)) =
      (triangleGrid.filter (fun p => 0 < μ p)).card := by
  rw [CutGrid.support_entries]
  have he (f : GridPt → ℕ) :
      (triangleGrid.filter (fun p => 0 < f p)).card =
      ∑ p ∈ triangleGrid, if 0 < f p then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [he,he]
  exact sum_flip (fun p => if 0 < μ p then 1 else 0) s

theorem energy_flip (hij : 8 < j) (hf : Prime F) (hd : F.totalDegree = d)
    (hd3 : 3 ≤ d) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (s : Bool) : Cut.Price.energy (CutGrid.entries (CutGrid.flip μ s)) ≤ (d-1)*(d-2) := by
  have hn : (n,j) ∉ triangleGrid := by
    intro h
    obtain ⟨⟨t,i⟩,ht,he⟩ := mem_image.mp h
    obtain ⟨ht,hi⟩ := mem_sigma.mp ht
    have hi' : i = j := congrArg Prod.snd he
    have h1 : t < 8 := mem_range.mp ht
    have h2 : i < t+1 := mem_range.mp hi
    omega
  have he := Cut.Price.genus_energy hf (by omega) hn hz (fun p _ => hm p)
  rw [hd] at he
  rw [energy_entries]
  exact (sum_flip (fun p => μ p * (μ p-1)) s).le.trans he

end Erdos699.Peaks.Eight.Quint.Geo.Priced
