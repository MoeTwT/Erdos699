module

public import Erdos699.EightGeoIntegral
import all Erdos699.EightGeoIntegral
import Erdos699.EightGeoBezout

/-!
# Bounds on the eight row sums from a polynomial nonzero at the candidate

The two equations are separated by evaluation at one rational point.
This allows the second degree to exceed the first. No restriction on the
number of marks is needed. We use every position in each triangular row.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset JetCover

set_option Elab.async false
set_option maxHeartbeats 2000000

theorem separated {F G : Biv} {P : Finset GridPt} {μ k : GridPt → ℕ}
    (hf : Prime F) (hd : 0 < F.totalDegree)
    {v : Fin 2 → ℤ} (hz : eval v F = 0) (hn : eval v G ≠ 0)
    (hm : ∀ p ∈ P, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hk : ∀ p ∈ P, ∀ e : Exp2, e 0 + e 1 < k p → (shiftAt (center p) G).coeff e = 0) :
    (∑ p ∈ P, μ p * k p) ≤ F.totalDegree * G.totalDegree := by
  let q : P → Fin 2 → ℚ := fun p => φ ∘ center p.val
  have hq : Function.Injective q := by
    intro a b he
    apply Subtype.ext
    apply Prod.ext
    · exact Nat.cast_injective (R:=ℤ) (injQ (congrFun he 0))
    · exact Nat.cast_injective (R:=ℤ) (injQ (congrFun he 1))
  have hnd : ¬ liftQ F ∣ liftQ G := by
    intro h
    have hh := map_dvd (eval (φ ∘ v)) h
    have he (A : Biv) : eval (φ ∘ v) (liftQ A) = φ (eval v A) :=
      (eval_map φ _ _).trans (eval₂_comp φ v A).symm
    rw [he,he,hz,map_zero,zero_dvd_iff] at hh
    exact hn (injQ (hh.trans (map_zero φ).symm))
  have ht := Intersection.bound q hq (fun p => μ p.val) (fun p => k p.val)
    (primeQ hf hd) hnd (fun p => orderQ (hm p.val p.property))
    (fun p => orderQ (hk p.val p.property))
  rw [degreeQ,degreeQ] at ht
  rw [← sum_attach]
  exact ht

def triangleGrid : Finset GridPt :=
  ((range 8).sigma fun t => range (t+1)).image fun p => (p.1,p.2)

def sectionOrder (μ : GridPt → ℕ) (t : ℕ) := ∑ s ∈ range (t+1), μ (t,s)

theorem row_bound {F G : Biv} {μ : GridPt → ℕ} {m : ℕ → ℕ} {D : ℕ}
    (hf : Prime F) (hd : 0 < F.totalDegree) (hg : G.totalDegree ≤ D)
    {v : Fin 2 → ℤ} (hz : eval v F = 0) (hn : eval v G ≠ 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hk : ∀ p : GridPt, p.1 < 8 → p.2 ≤ p.1 → ∀ e : Exp2, e 0 + e 1 < m p.1 →
      (shiftAt (center p) G).coeff e = 0) :
    (∑ t ∈ range 8, m t * sectionOrder μ t) ≤ F.totalDegree * D := by
  have ht := separated (P:=triangleGrid) (μ:=μ) (k:=fun p => m p.1)
    hf hd hz hn (fun p _ => hm p) (by
      intro p hp
      obtain ⟨⟨t,s⟩,hs,rfl⟩ := mem_image.mp hp
      exact hk (t,s) (mem_range.mp (mem_sigma.mp hs).1)
        (Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp hs).2)))
  apply le_trans _ (Nat.mul_le_mul_left _ hg)
  rw [triangleGrid,sum_image,sum_sigma] at ht
  · simp only [sectionOrder,mul_sum, Nat.mul_comm] at ht ⊢
    exact ht
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
    have h₁ : a = c := congrArg Prod.fst he
    have h₂ : b = d := congrArg Prod.snd he
    rw [h₁,h₂]

end Erdos699.Peaks.Eight.Quint.Geo
